/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.Parser

/-!
# Frontend regressions from the upstream source inventory

These small, independent examples check the syntax boundaries found by
comparing GHDL's testsuite with the Lean parser. Lossless reconstruction
is checked even for constructs whose execution is still unsupported.
-/

namespace LeanVHDLTest.Upstream.Grammar

open LeanVHDL.VHDLFrontEnd

/-- Verify a specific syntax node, including all trivia in the original text. -/
private def accepts (fragment : Fragment) (kind : CST.Kind) (source : String) : IO Unit := do
  let .ok tree := parse fragment source | throw (IO.userError s!"could not parse {source}")
  unless tree.source == source && !(tree.find kind).isEmpty do
    throw (IO.userError s!"lost {repr kind} or changed the source in {source}")

/-- A malformed production must fail before semantic analysis. -/
private def rejects (fragment : Fragment) (source : String) : IO Unit :=
  if let .ok _ := parse fragment source then throw (IO.userError s!"unexpectedly accepted {source}")
  else pure ()

/-- Exercise formal interfaces, aggregate targets, names and declarations. -/
def run : IO Unit := do
  let packageSource := "package compare is
  generic (type item; function same (a, b : item) return boolean is <>);
end package;"
  accepts .design .interfaceType packageSource
  accepts .design .interfaceSubprogram packageSource
  accepts .sequential .aggregate "(hi, lo) := pair;"
  accepts .concurrent .aggregate "with sel select (a, b) <= word when others;"
  accepts .declaration .protectedType "type lock is protected procedure take; end protected lock;"
  accepts .declaration .protectedType
    "type lock is protected body variable taken : boolean; end protected body lock;"
  accepts .declaration .attributeDecl "attribute flag of others : signal is true;"
  accepts .declaration .signature "attribute flag of f [integer return bit] : function is true;"
  for source in ["<< signal .top.u(2).q : bit >>", "<< variable ^.^.state : integer >>",
      "<< constant @work.pkg.bits : positive >>"] do
    accepts .expression .externalName source
  accepts .expression .binaryExpr "1 /* -- inside /* a single comment */ + 2"
  rejects .expression "1 /* no end"
  rejects .expression "<< signal .top(2) : bit >>"
  rejects .expression "<< file log : text >>"
  rejects .expression "<< constant @pkg.data : bit >>"
  rejects .declaration "type pair is record end record;"
  rejects .declaration "type bad is array (integer range <>, 0 to 4) of bit;"
  rejects .declaration "type bad is protected variable n : integer; end protected;"
  rejects .sequential "(a, b);"
  rejects .sequential "(a) := b;"
  for source in ["B\"_10\"", "X\"FF_\"", "4B\"10__01\""] do rejects .expression source

end LeanVHDLTest.Upstream.Grammar
