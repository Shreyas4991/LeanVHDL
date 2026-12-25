/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Verification.TextIO

/-!
# STD.TEXTIO simulation tests

The benches exercise the standard streams through VHDL calls. They check
how fields consume a line, how records survive suspension and how the
simulator handles bad input with and without a GOOD parameter.
-/

namespace LeanVHDLTest.StandardTextIO

open LeanVHDL

/-- Fail the suite with the relevant trace or diagnostic. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Read adjacent fields of different types. The five-bit vector exercises
both a partial leading digit and the order of descending array indices. -/
vhdl fields where
  use std.textio.all;

  entity fields is
  end entity;

  architecture sim of fields is
  begin
    process
      variable row, result : line;
      variable b : bit;
      variable bits : bit_vector(4 downto 0);
      variable good : boolean;
      variable ch : character;
      variable t : time;
      variable r : real;
      variable word : string(1 to 3);
      variable len : natural;
    begin
      readline(input, row);
      read(row, b);
      write(result, b);
      hex_read(row, bits, good);
      assert good;
      owrite(result, bits);
      hwrite(result, bits);
      binary_write(result, bits);
      read(row, good);
      write(result, good);
      read(row, ch);
      write(result, ch);
      wait for 1 ns;
      read(row, t);
      write(result, t);
      read(row, r);
      write(result, r, digits => 2);
      sread(row, word, len);
      write(result, word);
      write(result, len);
      write(result, justify("x", left, 3));
      writeline(output, result);
      assert result.all'length = 0 and row.all'length = 0;
      readline(input, row);
      oread(row, bits);
      hwrite(result, bits);
      bread(row, bits);
      bwrite(result, bits);
      read(row, word);
      swrite(result, word);
      writeline(output, result);
      readline(input, row);
      bread(row, bits, good);
      assert not good;
      read(row, r, good);
      assert not good;
      write(result, row.all);
      writeline(output, result);
      write(result, 1.25);
      write(result, 61 sec, unit => min);
      writeline(output, result);
      write(result, 15);
      tee(output, result);
      assert endfile(input);
      writeline(output, result);
      wait;
    end process;
  end architecture;
end vhdl

/-- Failed conversion preserves the unread text and copies out INTEGER'LEFT. The
subsequent assertion must retain all previously committed records. -/
vhdl badInput where
  use std.textio.all;

  entity bad_input is
  end entity;

  architecture sim of bad_input is
  begin
    process
      variable row, result : line;
      variable n : integer := 42;
      variable good : boolean;
    begin
      readline(input, row);
      read(row, n, good);
      assert not good and n = integer'left;
      write(result, row.all);
      writeline(output, result);
      read(row, n);
      writeline(output, result);
      wait;
    end process;
  end architecture;
end vhdl

/-- Two processes share INPUT across activations. A locally declared WRITE
has its own body even though the design imports TEXTIO. -/
vhdl sharing where
  use std.textio.all;

  entity sharing is
  end entity;

  architecture sim of sharing is
  begin
    process
      variable row : line;
      procedure write(variable dest : inout line) is
      begin
        swrite(dest, "!");
      end procedure;
    begin
      readline(input, row);
      write(row);
      wait for 2 ns;
      writeline(output, row);
      std.env.finish;
      wait;
    end process;
    process
      variable row : line;
    begin
      wait for 1 ns;
      readline(input, row);
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- Check binary64 arithmetic and round-trip decimal formatting.
The first field is also a fixture for VHDL2008StandardVsGHDL.md. -/
vhdl realOutput where
  use std.textio.all;

  entity real_output is
  end entity;

  architecture sim of real_output is
  begin
    process
      variable row : line;
    begin
      write(row, 0.1 + 0.2);
      writeline(output, row);
      write(row, 0.3);
      writeline(output, row);
      write(row, 1.2345678901234567);
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- No user file declaration may open a host path. -/
vhdl externalFile where
  use std.textio.all;

  entity external_file is
  end entity;

  architecture sim of external_file is
    file f : text open read_mode is "hidden.txt";
  begin
  end architecture;
end vhdl

/-- Check the source of a rejected operation as well as the reason. -/
private def reject (source : VHDLFrontEnd.CST.Tree) (limits : Simulation.Limits) (part : String) : IO Unit := do
  let .error message := LeanVHDL.trace source (limits := limits)
    | throw (IO.userError s!"expected an error containing {part}")
  ensure (message.contains part && message.contains ":") message

/-- Every loop iteration supplies a different OUT length. A failed read
leaves the line and the surrounding elements intact. The slice itself is undefined. -/
vhdl sliceReads where
  use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable l : line := new string'("0110X");
      variable bits : bit_vector(1 to 6) := "111111";
      variable good : boolean;
    begin
      for n in 3 downto 1 loop
        read(l, bits(2 to n+1), good);
        if n = 3 then
          assert good and bits = "101111" and l.all = "0X";
        elsif n = 2 then
          assert not good and bits(1) = '1' and bits(4 to 6) = "111" and l.all = "0X";
          bits := "111111";
        else
          assert good and bits = "101111" and l.all = "X";
        end if;
      end loop;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Run independent simulations to check isolation, termination and output order. -/
def run : IO Unit := do
  let slices ← IO.ofExcept (LeanVHDL.trace sliceReads)
  ensure (!slices.hasErrors && slices.messages.map (·.text) == #["completed"])
    s!"dynamic TEXTIO slice read failed {repr slices.messages}"
  let source := Examples.TextIO.source
  let run ← IO.ofExcept (LeanVHDL.trace source (limits := {inputLines := ["12", "oops", "-5", "3"]}))
  ensure (run.outputLines == #["sum =   12", "skipped oops", "sum =    7", "sum =   10"] &&
    run.timeFs == 4000000 && !run.hasErrors) s!"unexpected accumulator output {repr run.outputLines}"
  let empty ← IO.ofExcept (LeanVHDL.trace source)
  ensure (empty.outputLines.isEmpty && empty.timeFs == 0) "stream state leaked between simulations"
  let inputLines := [" 1 1B True: 2.5 NS 1.25 end", "3_3 10001abc", "10__001"]
  let mixed ← IO.ofExcept (LeanVHDL.trace fields (limits := {inputLines}))
  let expected := #["1331B11011true:2.5 ns1.25end3x  ", "1B10001abc", "10__001",
    "1.25e+01.0166666666666666 min", "1515", "", ""]
  ensure (!mixed.hasErrors && mixed.outputLines == expected)
    s!"unexpected fields {repr mixed.outputLines} {repr mixed.messages}"
  let wave ← IO.ofExcept (Widgets.Waveform.ofTrace mixed)
  ensure (wave.outputLines == mixed.outputLines && wave.toText.contains "1B10001abc")
    "missing TEXTIO output in the waveform"
  let decimals ← IO.ofExcept (LeanVHDL.trace realOutput)
  ensure (decimals.outputLines == #["3.0000000000000004e-1", "3.0e-1", "1.2345678901234567e+0"])
    s!"unexpected REAL formatting {repr decimals.outputLines}"
  let shared ← IO.ofExcept (LeanVHDL.trace sharing (limits := {inputLines := ["first", "second"]}))
  ensure (shared.outputLines == #["second", "first!"] && shared.completion.exitRequest?.isSome)
    "process-local buffers or shared stream order changed"
  let failed ← IO.ofExcept (LeanVHDL.trace badInput (limits := {inputLines := [" xx"]}))
  ensure (failed.completion == .severityLimit && failed.outputLines == #[" xx"] &&
    failed.messages.size == 1 && failed.messages[0]!.severity == .failure &&
    failed.messages[0]!.text == "integer read failure") s!"wrong failure {repr failed.messages}"
  let resumed ← IO.ofExcept (LeanVHDL.trace badInput
    (limits := {inputLines := ["bad"], stopSeverity := none}))
  ensure (resumed.hasErrors && resumed.outputLines == #["bad", ""]) "ignored severity policy"
  reject badInput {} "end of STD.TEXTIO.INPUT"
  reject source {inputLines := ["1"], maxLineLength := 8} "line length limit"
  reject badInput {inputLines := ["λ"]} "VHDL CHARACTER"
  reject externalFile {} "FILE_OPEN NAME_ERROR"
  IO.println "TEXTIO passed stream, overload, formatting and failure checks."

end LeanVHDLTest.StandardTextIO
