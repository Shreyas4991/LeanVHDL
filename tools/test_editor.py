#!/usr/bin/env python3
# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: LeanVHDL Contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Check embedded VHDL through the same language-server requests VS Code sends.

Run lake env python3 tools/test_editor.py after building the test library.
All positions are derived from fixture source, including UTF-16 columns.
"""

import json
from pathlib import Path
import signal
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
TEST = ROOT / "LeanVHDLTest"
FIFO = TEST / "Examples/LeanFiles/AsyncFIFO"
DESIGN = FIFO / "Design.lean"
CHAIN = FIFO / "Chain.lean"
PAUSE = FIFO / "Pause.lean"
EDITOR = TEST / "Frontend/Editor.lean"


def token_range(path, marker):
    """Locate a unique line fragment with the desired identifier between bars."""
    before, token, after = marker.split("|")
    fragment = before + token + after
    [(line, source)] = [
        (n, line) for n, line in enumerate(path.read_text().splitlines()) if fragment in line
    ]
    offset = source.index(fragment) + len(before)

    def position(column):
        return {"line": line, "character": len(source[:column].encode("utf-16-le")) // 2}

    return {"start": position(offset), "end": position(offset + len(token))}


class Server:
    """One local Lean server. Serialize requests so notifications can be skipped."""

    def __init__(self):
        self.process = subprocess.Popen(
            ["lean", "--server"], cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE
        )
        self.serial = 0
        self.open_file = None

    def send(self, method, params, **extra):
        data = json.dumps(dict(jsonrpc="2.0", method=method, params=params, **extra)).encode()
        self.process.stdin.write(b"Content-Length: %d\r\n\r\n" % len(data) + data)
        self.process.stdin.flush()

    def request(self, method, params):
        self.serial += 1
        self.send(method, params, id=self.serial)
        stream = self.process.stdout
        while True:
            headers = {}
            while True:
                line = stream.readline()
                if not line:
                    raise RuntimeError("Lean server closed the connection")
                if not line.strip():
                    break
                key, value = line.split(b":", 1)
                headers[key.lower()] = value.strip()
            message = json.loads(stream.read(int(headers[b"content-length"])))
            if message.get("method") == "textDocument/publishDiagnostics":
                errors = [d for d in message["params"]["diagnostics"] if d.get("severity") == 1]
                if errors:
                    raise AssertionError(errors)
            if message.get("id") == self.serial and "method" not in message:
                if "error" in message:
                    raise RuntimeError(message["error"])
                return message["result"]

    def close_document(self):
        if self.open_file:
            self.send("textDocument/didClose", {"textDocument": {"uri": self.open_file.as_uri()}})
            self.open_file = None

    def query(self, method, path, span):
        document = {"uri": path.as_uri()}
        if self.open_file != path:
            self.close_document()
            source = dict(document, languageId="lean4", version=1, text=path.read_text())
            self.send("textDocument/didOpen", {"textDocument": source})
            self.open_file = path
        return self.request("textDocument/" + method, dict(textDocument=document, position=span["start"]))

    def stop(self):
        try:
            self.close_document()
            self.request("shutdown", {})
            self.send("exit", {})
            self.process.stdin.close()
            self.process.wait(timeout=10)
        finally:
            if self.process.poll() is None:
                self.process.terminate()
                self.process.wait(timeout=5)
            self.process.stdout.close()


class EditorTests(unittest.TestCase):
    """Require exact identifier ranges at both ends, even for equal spellings."""

    @classmethod
    def setUpClass(cls):
        def timeout(*_):
            raise TimeoutError("Timed out waiting for the Lean language server")

        signal.signal(signal.SIGALRM, timeout)
        signal.alarm(120)
        cls.addClassCleanup(signal.alarm, 0)
        cls.server = Server()
        cls.addClassCleanup(cls.server.stop)
        cls.server.request("initialize", dict(processId=None, rootUri=ROOT.as_uri(), capabilities={}))
        cls.server.send("initialized", {})

    def link(self, path, marker, description, target, declaration):
        span = token_range(path, marker)
        hover = self.server.query("hover", path, span)
        self.assertIsNotNone(hover, marker)
        self.assertEqual(hover["range"], span, marker)
        self.assertEqual(hover["contents"]["kind"], "markdown")
        self.assertIn(description, hover["contents"]["value"], marker)
        [definition] = self.server.query("definition", path, span)
        self.assertEqual(definition["targetUri"], target.as_uri())
        self.assertEqual(definition["targetSelectionRange"], token_range(target, declaration))

    def help_text(self, path, marker, description):
        """Check token-specific help without a spurious jump into the Lean elaborator."""
        span = token_range(path, marker)
        hover = self.server.query("hover", path, span)
        self.assertIsNotNone(hover, marker)
        self.assertEqual(hover["range"], span, marker)
        self.assertIn(description, hover["contents"]["value"], marker)
        self.assertFalse(self.server.query("definition", path, span), marker)

    def test_language_help(self):
        for marker, description in [
            ("|entity| bench is", "design's interface"),
            ("dut : |entity| work", "Instantiates an entity"),
            ("source_clk |after| 2 ns", "Schedules a signal update"),
            ("after 2 ns when |now|", "current simulation time"),
            ("after 2 |ns| when", "Nanosecond"),
            ("signal link_clk : |bit|", "two-valued logic"),
            ("wait |for| 48 ns", "timeout"),
            ("|for| cycle in", "Runs the loop"),
        ]:
            with self.subTest(reference=marker):
                self.help_text(PAUSE, marker, description)
        self.help_text(EDITOR, "|ENTITY| timing_example", "design's interface")
        self.help_text(EDITOR, "|entity| single is", "design's interface")
        self.help_text(EDITOR, "std.standard.|now|", "impure function NOW")
        self.link(EDITOR, "wait for |NOW|", "Locally chosen delay", EDITOR,
                  "constant |now| : time")

    def test_library_prefix(self):
        self.link(PAUSE, "dut : entity |work|.fifo_chain", "Two asynchronous FIFOs", CHAIN,
                  "entity |fifo_chain| is")
        self.link(PAUSE, "dut : entity work.|fifo_chain|", "Two asynchronous FIFOs", CHAIN,
                  "entity |fifo_chain| is")
        self.link(CHAIN, "ingress : entity |work|.async_fifo", "work.async_fifo", DESIGN,
                  "entity |async_fifo| is")

    def test_buffer_edit(self):
        """A hover must follow an unsaved edit without a rebuild or a disk write."""
        span = token_range(EDITOR, "pick(x => |a|)")
        original = self.server.query("hover", EDITOR, span)
        self.assertIn("Shared description.", original["contents"]["value"])
        edited = EDITOR.read_text().replace("--! Shared description.", "--! Edited input.")
        self.server.send("textDocument/didChange", {
            "textDocument": {"uri": EDITOR.as_uri(), "version": 2},
            "contentChanges": [{"text": edited}],
        })
        try:
            hover = self.server.query("hover", EDITOR, span)
            self.assertEqual(hover["range"], span)
            self.assertIn("Edited input.", hover["contents"]["value"])
            self.assertNotIn("Shared description.", hover["contents"]["value"])
        finally:
            self.server.close_document()

    def test_imported_package(self):
        alu = TEST / "Examples/LeanFiles/Sequential/ALU"
        bench = alu / "Bench.lean"
        package = alu / "Operations.lean"
        self.link(bench, "use work.|alu_ops|.all", "package alu_ops", package,
                  "package |alu_ops| is")
        self.link(bench, "signal a : |word|", "subtype word", package,
                  "subtype |word| is")
        self.link(bench, "result <= |compute|(", "function compute", package,
                  "function |compute|(op : integer; a, b : word) return word;")

    def test_declaration_and_generic(self):
        self.link(DESIGN, "      |wclk| : in bit;", "accepts a write", DESIGN,
                  "      |wclk| : in bit;")
        self.link(DESIGN, "wclk  => |wclk|", "accepts a write", DESIGN,
                  "      |wclk| : in bit;")
        self.link(DESIGN, "subtype pointer is unsigned(|address_bits| downto", "FIFO holds",
                  DESIGN, "|address_bits| : positive := 2")

    def test_imported_ports(self):
        self.link(CHAIN, "ingress : entity work.|async_fifo|", "Byte FIFO", DESIGN,
                  "entity |async_fifo| is")
        self.link(CHAIN, "|wclk|  => source_clk", "accepts a write", DESIGN,
                  "|wclk| : in bit;")
        self.link(CHAIN, "|rclk|  => link_clk", "accepts a read", DESIGN,
                  "      |rclk| : in bit;")
        self.link(CHAIN, "wclk  => |source_clk|", "Clocks writes", CHAIN,
                  "|source_clk| : in bit;")
        self.link(CHAIN, "|empty| => first_empty", "No data available", DESIGN,
                  "|empty| : out boolean ")

    def test_same_spelling(self):
        self.link(PAUSE, "|link_clk|   => link_clk", "A stopped clock leaves", CHAIN,
                  "|link_clk| : in bit;")
        self.link(PAUSE, "link_clk   => |link_clk|", "first 48 ns", PAUSE,
                  "signal |link_clk| : bit;")

    def test_scopes_and_profiles(self):
        for marker, description, target in [
            ("constant initial_mask : bit := |mask|", "Architecture constant", "constant |mask| : bit"),
            ("xor |MASK|", "Local copy", "variable |mask| : bit"),
            ("data.|valid| :=", "Byte validity", "|valid| : bit;"),
            ("|pick|(x => a)", "Select a bit", "function |pick|(x : bit)"),
            ("pick(|x| => a)", "x : bit", "function pick(|x| : bit)"),
            ("|pick|(0)", "Convert an integer", "function |pick|(x : integer)"),
            ("|drive|(dest =>", "Drive a bit", "procedure |drive|(signal dest : out bit; value : in bit)"),
            ("dest => |y|", "Sampled output", "|y| : out bit"),
            ("result <= |pin|", "Quoted input", "|pin| : in bit;"),
        ]:
            with self.subTest(reference=marker):
                self.link(EDITOR, marker, description, EDITOR, target)

    def test_unresolved_formal(self):
        self.help_text(EDITOR, "entity |work|.repeated", "current working library")
        span = token_range(EDITOR, "|clk| => clk")
        hover = self.server.query("hover", EDITOR, span)
        self.assertEqual(hover["range"], span)
        self.assertIn("No unique VHDL declaration", hover["contents"]["value"])
        self.assertFalse(self.server.query("definition", EDITOR, span))
        self.link(EDITOR, "clk => |clk|", "Caller clock", EDITOR, "signal |clk| : bit;")


if __name__ == "__main__":
    unittest.main()
