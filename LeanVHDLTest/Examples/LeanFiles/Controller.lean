/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Widgets.Netlist
import LeanVHDLTest.CircuitIR.Synthesis.Memory

/-!
# State encoding and memory synthesis

The controller has three phases. The first command uses two state bits
and the second uses one per phase. Follow `controller` to inspect the VHDL.
The sequencer uses a process variable for the phase and addresses a RAM.
-/

open LeanVHDLTest.Synthesis

#synth_vhdl controller.source

#synth_vhdl controller.source (encoding := .oneHot) (optimize := true)

#synth_vhdl sequencer.source (encoding := .oneHot) (optimize := true)

#synth_vhdl dual.source (optimize := true)

-- Search for RAM to inspect the memory and follow its write enables.
#netlist_vhdl sequencer.source (encoding := .oneHot) (optimize := true)
