/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Basic
import LeanVHDL.Standard.VHDL2008.STD.Standard
import LeanVHDL.Standard.VHDL2008.STD.TextIO
import LeanVHDL.Standard.VHDL2008.STD.Env
import LeanVHDL.Standard.VHDL2008.IEEE.StdLogic1164
import LeanVHDL.Standard.VHDL2008.IEEE.StdLogicTextIO
import LeanVHDL.Standard.VHDL2008.IEEE.NumericBit
import LeanVHDL.Standard.VHDL2008.IEEE.NumericBitUnsigned
import LeanVHDL.Standard.VHDL2008.IEEE.NumericStd
import LeanVHDL.Standard.VHDL2008.IEEE.NumericStdUnsigned
import LeanVHDL.Standard.VHDL2008.IEEE.MathReal
import LeanVHDL.Standard.VHDL2008.IEEE.MathComplex
import LeanVHDL.Standard.VHDL2008.IEEE.FixedFloatTypes
import LeanVHDL.Standard.VHDL2008.IEEE.FixedGenericPkg
import LeanVHDL.Standard.VHDL2008.IEEE.FixedPkg
import LeanVHDL.Standard.VHDL2008.IEEE.FloatGenericPkg
import LeanVHDL.Standard.VHDL2008.IEEE.FloatPkg
import LeanVHDL.Standard.VHDL2008.IEEE.BitContext
import LeanVHDL.Standard.VHDL2008.IEEE.StdContext

/-!
# VHDL-2008 standard library designs

The STD and IEEE modules embed package declarations, bodies and contexts as VHDL
quotations. This catalog assigns each syntax tree its original file name and logical
library. Lean clients can inspect the parsed designs without reading files or running
the VHDL parser again.

The semantic analyzer supplies built-in operations separately. Embedding the designs
does not by itself install their declarations into an analysis environment.
-/

namespace LeanVHDL.ResolvedCore.Standard

/-- All quoted design files in stable order, with declarations before their bodies. -/
def sources : List SourceFile := [
  ⟨"std/v08/standard.vhdl", STD.standard, "std"⟩,
  ⟨"std/v08/textio.vhdl", STD.textIO, "std"⟩,
  ⟨"std/v08/textio-body.vhdl", STD.textIOBody, "std"⟩,
  ⟨"std/v08/env.vhdl", STD.env, "std"⟩,
  ⟨"std/v08/env-body.vhdl", STD.envBody, "std"⟩,
  ⟨"ieee2008/std_logic_1164.vhdl", IEEE.stdLogic1164, "ieee"⟩,
  ⟨"ieee2008/std_logic_1164-body.vhdl", IEEE.stdLogic1164Body, "ieee"⟩,
  ⟨"ieee2008/std_logic_textio.vhdl", IEEE.stdLogicTextIO, "ieee"⟩,
  ⟨"ieee2008/numeric_bit.vhdl", IEEE.numericBit, "ieee"⟩,
  ⟨"ieee2008/numeric_bit-body.vhdl", IEEE.numericBitBody, "ieee"⟩,
  ⟨"ieee2008/numeric_bit_unsigned.vhdl", IEEE.numericBitUnsigned, "ieee"⟩,
  ⟨"ieee2008/numeric_bit_unsigned-body.vhdl", IEEE.numericBitUnsignedBody, "ieee"⟩,
  ⟨"ieee2008/numeric_std.vhdl", IEEE.numericStd, "ieee"⟩,
  ⟨"ieee2008/numeric_std-body.vhdl", IEEE.numericStdBody, "ieee"⟩,
  ⟨"ieee2008/numeric_std_unsigned.vhdl", IEEE.numericStdUnsigned, "ieee"⟩,
  ⟨"ieee2008/numeric_std_unsigned-body.vhdl", IEEE.numericStdUnsignedBody, "ieee"⟩,
  ⟨"ieee2008/math_real.vhdl", IEEE.mathReal, "ieee"⟩,
  ⟨"ieee2008/math_real-body.vhdl", IEEE.mathRealBody, "ieee"⟩,
  ⟨"ieee2008/math_complex.vhdl", IEEE.mathComplex, "ieee"⟩,
  ⟨"ieee2008/math_complex-body.vhdl", IEEE.mathComplexBody, "ieee"⟩,
  ⟨"ieee2008/fixed_float_types.vhdl", IEEE.fixedFloatTypes, "ieee"⟩,
  ⟨"ieee2008/fixed_generic_pkg.vhdl", IEEE.fixedGenericPkg, "ieee"⟩,
  ⟨"ieee2008/fixed_generic_pkg-body.vhdl", IEEE.fixedGenericPkgBody, "ieee"⟩,
  ⟨"ieee2008/fixed_pkg.vhdl", IEEE.fixedPkg, "ieee"⟩,
  ⟨"ieee2008/float_generic_pkg.vhdl", IEEE.floatGenericPkg, "ieee"⟩,
  ⟨"ieee2008/float_generic_pkg-body.vhdl", IEEE.floatGenericPkgBody, "ieee"⟩,
  ⟨"ieee2008/float_pkg.vhdl", IEEE.floatPkg, "ieee"⟩,
  ⟨"ieee2008/ieee_bit_context.vhdl", IEEE.bitContext, "ieee"⟩,
  ⟨"ieee2008/ieee_std_context.vhdl", IEEE.stdContext, "ieee"⟩
]

end LeanVHDL.ResolvedCore.Standard
