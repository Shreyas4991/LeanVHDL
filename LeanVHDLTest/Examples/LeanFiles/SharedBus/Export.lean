/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.SharedBus.Bench

/-!
# Exporting a shared bus simulation

The viewer shows one bus. Expand `bench.lines` to inspect the two conflicting
bits at 15 ns. Enter `bus` in the third toolbar row and choose **Save VCD**
or **Save JSON**. Each file includes all 16 signals from the testbench and
the two transceivers, even though only one signal is visible.
-/

namespace LeanVHDLTest.Examples.SharedBus

#trace_vhdl bench "bench.lines" (imports := [transceiver]) (until := 40 ns)

end LeanVHDLTest.Examples.SharedBus
