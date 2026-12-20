/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import Lean

/-!
# Reading VHDL source text

File quotations and the command-line reader share a decoder so that diagnostics and
token spans refer to the same text regardless of how a design entered Lean.
-/

namespace LeanVHDL.VHDLFrontEnd

/-- Decode UTF-8 when possible. Older VHDL files may use Latin-1, in which case every
byte denotes its corresponding Unicode code point. -/
def readSourceText (path : System.FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile path
  if let some source := String.fromUTF8? bytes then
    return source
  return String.ofList (bytes.data.toList.map (fun b => Char.ofNat b.toNat))

end LeanVHDL.VHDLFrontEnd
