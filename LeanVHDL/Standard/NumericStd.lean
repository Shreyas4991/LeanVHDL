/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.NumericPackage

/-!
# Signed and unsigned vector arithmetic

NUMERIC_STD and NUMERIC_BIT interpret the leftmost element as the most significant bit
regardless of the array direction. The evaluator keeps logic levels for
structural operations such as RESIZE. Arithmetic first removes strength,
then uses exact integers and encodes the result at the width specified
by the selected overload. This keeps intermediate products and carries
independent of the host word size.

Constant evaluation and simulation share this evaluator. The simulator
also delivers package diagnostics at the call's simulation instant.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Numeric

/-- NUMERIC_STD uses assertions for arithmetic checks and reports for
invalid matching comparisons. Both obey the simulator's severity policy. -/
inductive DiagnosticKind where
  /-- A recoverable warning, such as a truncated conversion. -/
  | warning
  /-- DIVMOD encountered a zero denominator. -/
  | assertionError
  /-- A matching order comparison encountered a dash. -/
  | reportError
  deriving BEq

/-- A package function's return value and any diagnostic raised while computing it. -/
structure Outcome where
  /-- Value in the result type's enumeration order or INTEGER representation. -/
  value : Value
  /-- Optional VHDL message, including the package name. -/
  message : Option String := none
  /-- Classification used when the operation produces a diagnostic. -/
  kind : DiagnosticKind := .warning

/-- Origin and direction of a vector searched by FIND_LEFTMOST or FIND_RIGHTMOST. -/
structure Indexing where
  /-- VHDL index of the first element in storage order. -/
  left : Int
  /-- Whether successive positions increase the VHDL index. -/
  ascending : Bool

/-- Encode a STD_ULOGIC scalar in the nominal type's enumeration order. -/
private def bit (state : Logic) : Value := .enumeration state.index

/-- Convert an integral value to the exact numeric representation used by the IR. -/
private def integer (n : Int) : Value := .number (Rat.ofInt n)

/-- Return BOOLEAN from a comparison. -/
private def truth (b : Bool) : Value := .enumeration (if b then 1 else 0)

/-- Accept only checked logic elements. -/
private def level (value : Value) : Except String Logic := do
  let .enumeration i := value | throw "expected a logic value"
  let some state := Logic.all[i]? | throw "invalid logic value"
  return state

/-- Accept INTEGER values without rounding fractional inputs. -/
private def number (value : Value) : Except String Int := do
  let .number n := value | throw "expected an integer"
  unless n.den == 1 do throw "expected an integral operand"
  return n.num

/-- Bound allocation even for an unconstrained function result with a dynamic SIZE. -/
private def width (value : Value) : Except String Nat := do
  let .array xs := value | do
    let n ← number value
    unless 0 ≤ n && n ≤ 100000 do throw "vector size outside the supported range 0 to 100000"
    return n.toNat
  return xs.length

/-- Interpret a strong or weak binary vector. A single metavalue invalidates
the entire operand. Empty arrays are handled before arithmetic. -/
def decode (signed : Bool) (xs : List Value) : Option Int := do
  let mut result : Int := 0
  for x in xs do
    let state ← (level x).toOption
    match state.toX01 with
    | .one => result := 2 * result + 1
    | .zero => result := 2 * result
    | _ => return ← none
  if signed && xs.head?.any (fun x => x == bit .one || x == bit .high) then
    result := result - 2 ^ xs.length
  return result

/-- Encode the low bits modulo 2^size, including negative two's complement values. -/
def encode (size : Nat) (n : Int) : List Value := Id.run do
  let residue := (n % (2 ^ size : Int)).toNat
  let mut bits := []
  for i in [:size] do
    bits := bit (if residue.testBit i then .one else .zero) :: bits
  return bits

/-- A signed resize always retains the old sign bit, even when narrowing.
For example, resizing 0111 to three bits produces 011. -/
private def resize (signed : Bool) (xs : List Value) (size : Nat) : List Value :=
  let sign := if signed then xs.head?.getD (bit .zero) else bit .zero
  if size == 0 then []
  else if xs.length ≤ size then List.replicate (size - xs.length) sign ++ xs
  else if signed then sign :: xs.drop (xs.length - size + 1)
  else xs.drop (xs.length - size)

/-- Check representability without narrowing the value. -/
private def fits (signed : Bool) (size : Nat) (n : Int) : Bool :=
  let bound := (2 : Int) ^ (if signed then size - 1 else size)
  (if signed then -bound else 0) ≤ n && n < bound

/-- TO_SIGNED and TO_UNSIGNED truncate modulo the target width. -/
private def convert (signed : Bool) (n : Int) (size : Nat) : Except String Outcome := do
  if !signed && n < 0 then throw "TO_UNSIGNED requires a NATURAL argument"
  let name := if signed then "TO_SIGNED" else "TO_UNSIGNED"
  let message := if size > 0 && !fits signed size n then
      some s!"NUMERIC_STD.{name}: vector truncated"
    else none
  return {value := .array (encode size n), message}

/-- The conversion to INTEGER returns zero with a warning for null or
unknown operands. A result outside the target STANDARD range is an error. -/
private def toInteger (signed : Bool) (xs : List Value) : Except String Outcome := do
  let some n := if xs.isEmpty then none else decode signed xs
    | let reason := if xs.isEmpty then "null" else "metavalue"
      return {value := integer 0, message := some s!"NUMERIC_STD.TO_INTEGER: {reason} detected, returning 0"}
  unless fits true 32 n do throw "TO_INTEGER result outside STANDARD.INTEGER"
  -- Both IEEE bodies evaluate -(XARG + 1) for negative numbers. The
  -- positive addend does not fit in a one-bit SIGNED operand.
  let message ← if signed && n < 0 && xs.length == 1 then
      pure (← convert true 1 1).message else pure none
  return {value := integer n, message}

/-- Logical shifts always fill with zeros. SHIFT_RIGHT, SRA and reversed
SLA replicate the sign bit on signed vectors. Rotations wrap at the width. -/
private def shift (op : String) (signed : Bool) (xs : List Value) (count : Int) :
    Except String Outcome := do
  if count < 0 && (op.startsWith "shift_" || op.startsWith "rotate_") then
    throw "shift or rotation count must be NATURAL"
  if xs.isEmpty then return {value := .array []}
  let left := (["shift_left", "rotate_left", "sll", "sla", "rol"].contains op) != (count < 0)
  if ["rotate_left", "rotate_right", "rol", "ror"].contains op then
    let k := count.natAbs % xs.length
    let n := if left then k else xs.length - k
    return {value := .array (xs.drop n ++ xs.take n)}
  let k := min count.natAbs xs.length
  let sign := signed && !left && !["sll", "srl"].contains op
  let padding := List.replicate k (if sign then xs.head! else bit .zero)
  return {value := .array (if left then xs.drop k ++ padding else padding ++ xs.take (xs.length - k))}

/-- Numeric bitwise functions share the STD_LOGIC_1164 truth tables. Signed
octal and hexadecimal formatting extends the sign to a complete group. -/
def logicOperation (op : String) (signed : Bool) (result : TypeId) (args : List Value) :
    Option Value := do
  let size := if op == "to_hstring" then 4 else if op == "to_ostring" then 3 else 1
  let args := match args with
    | [.array xs] =>
      if signed && size > 1 then
        [.array (resize true xs (((xs.length + size - 1) / size) * size))]
      else args
    | _ => args
  let target := if Builtin.numericVector result then Builtin.logicVector else result
  IEEE.evaluate op Builtin.logicVector target args

/-- Return a VHDL index rather than a zero-based storage offset. Arithmetic
expressions without an object constraint use LENGTH-1 downto 0. -/
private def findIndex (xs : List Value) (key : Logic) (right : Bool)
    (bounds : Option Indexing) : Except String Outcome := do
  let range := bounds.getD { left := Int.ofNat xs.length - 1, ascending := false }
  let mut result : Int := -1
  for x in xs, i in [:xs.length] do
    if matchesLogic (← level x) key then
      result := if range.ascending then range.left + i else range.left - i
      if !right then break
  return {value := integer result}

/-- STD_MATCH uses positional correspondence without numeric extension. -/
private def stdMatch (a b : Value) : Except String Outcome := do
  if let .array xs := a then
    let .array ys := b | throw "expected two arrays"
    if xs.isEmpty || ys.isEmpty || xs.length != ys.length then
      let cause := if xs.isEmpty || ys.isEmpty then "null detected" else "L'LENGTH /= R'LENGTH"
      return {value := truth false, message := some s!"NUMERIC_STD.STD_MATCH: {cause}, returning FALSE"}
    for x in xs, y in ys do
      unless matchesLogic (← level x) (← level y) do return {value := truth false}
    return {value := truth true}
  return {value := truth (matchesLogic (← level a) (← level b))}

/-- Matching equality preserves U and X. A dash matches every logic value. -/
private def matchingEqual (signed negate : Bool) (a b : List Value) : Except String Outcome := do
  let size := max a.length b.length
  let mut state := Logic.one
  for x in resize signed a size, y in resize signed b size do
    let l ← level x
    let r ← level y
    if l == .dc || r == .dc then continue
    if l == .u || r == .u then return {value := bit .u}
    if l.toX01 == .x || r.toX01 == .x then state := .x
    else if state != .x && l.toX01 != r.toX01 then state := .zero
  return {value := bit (if negate then state.not else state)}

/-- In a mixed overload an integer normally converts to the width of
the vector. Ordinary comparisons and division use its full magnitude. -/
private def operand (signed : Bool) (size : Nat) (value : Value) : Except String (List Value) := do
  match value with
  | .array xs => return xs
  | .number _ =>
    let n ← number value
    if !signed && n < 0 then throw "unsigned operand must be NATURAL"
    return encode size n
  | .enumeration _ => return List.replicate (size - 1) (bit .zero) ++ [value]
  | _ => throw "invalid numeric operand"

/-- Numeric relations compare extended values, independently of width. -/
private def relation (op : String) (l r : Int) : Bool :=
  match op with
  | "=" | "?=" => l == r
  | "/=" | "?/=" => l != r
  | "<" | "?<" => l < r
  | "<=" | "?<=" => l ≤ r
  | ">" | "?>" => l > r
  | _ => l ≥ r

/-- The package first represents a scalar dividend at least as widely as
the divisor. For a signed minimum divided by −1, the quotient wraps at
this intermediate width *before* RESIZE preserves the resulting sign. -/
private def scalarQuotient (signed : Bool) (width : Nat) (dividend quotient : Int) : Outcome := Id.run do
  let magnitude := if dividend < 0 then -(dividend + 1) else dividend
  let needed := if magnitude == 0 then 1 else magnitude.toNat.log2 + (if signed then 2 else 1)
  let size := max width needed
  let bits := encode size quotient
  let narrowed := resize signed bits width
  let message := if size > width && resize signed narrowed size != bits then
      some "NUMERIC_STD.\"/\": Quotient Truncated"
    else none
  return {value := .array narrowed, message}

/-- Execute arithmetic, ordering and matching comparisons. Products have
the sum of the widths, quotients the dividend width, and remainders the
divisor width. Unary negation and ABS wrap at the original width. -/
private def arithmetic (op : String) (signed : Bool) (args : List Value) :
    Except String Outcome := do
  let a :: tail := args | throw "missing numeric operand"
  let b := tail.head?.getD a
  let size := match a, b with
    | .array xs, .array ys => max xs.length ys.length
    | .array xs, _ | _, .array xs => xs.length
    | _, _ => 0
  let xs ← operand signed size a
  let ys ← operand signed size b
  let matching := op.startsWith "?"
  let compare := ["=", "/=", "<", "<=", ">", ">="].contains op
  let division := ["/", "mod", "rem"].contains op
  let empty := xs.isEmpty || ys.isEmpty
  if empty && !(compare || matching) then return {value := .array []}
  -- Overloads A.23 and A.25 short-circuit before examining the dividend
  -- when the scalar denominator needs more bits than the left vector.
  if op == "/" then
    if let .number scalar := b then
      unless fits signed size scalar.num do
        return {value := .array (List.replicate size (bit .zero))}
  if matching && !empty then
    if op == "?=" || op == "?/=" then return ← matchingEqual signed (op == "?/=") xs ys
    if xs.contains (bit .dc) || ys.contains (bit .dc) then
      return {value := bit .x, message := some s!"NUMERIC_STD.\"{op}\": '-' found in compare string", kind := .reportError}
  let width := match op with
    | "*" => xs.length + ys.length
    | "/" => xs.length
    | "rem" | "mod" => ys.length
    | _ => size
  -- The mixed overloads convert the scalar before the vector operation
  -- propagates metavalues. Even an all-X result can carry a warning.
  let mut conversionWarning := none
  if !division && !compare && !matching then
    for arg in args do
      if let .number scalar := arg then
        if !fits signed size scalar.num then
          conversionWarning := (← convert signed scalar.num size).message
  let read := fun (raw : Value) (bits : List Value) =>
    if empty then none
    else if (division || compare) && raw matches .number _ then (number raw).toOption
    else decode signed bits
  let (some l, some r) := (read a xs, read b ys) | do
    if compare then
      let cause := if empty then "null argument" else "metavalue"
      let value := op == "/="
      return {value := truth value, message := some s!"NUMERIC_STD.\"{op}\": {cause} detected, returning {(toString value).toUpper}"}
    if matching then
      let message := if empty then some s!"NUMERIC_STD.\"{op}\": null detected, returning X" else none
      return {value := bit .x, message}
    return {value := .array (List.replicate width (bit .x)), message := conversionWarning}
  if compare then return {value := truth (relation op l r)}
  if matching then return {value := bit (if relation op l r then .one else .zero)}
  if division && r == 0 then
    return {
      value := .array (List.replicate width (bit .x))
      message := some "NUMERIC_STD.DIVMOD: DIV, MOD, or REM by zero"
      kind := .assertionError }
  let n ← match op with
    | "+" => pure (l + r)
    | "-" => pure (if tail.isEmpty then -l else l - r)
    | "abs" => pure (Int.ofNat l.natAbs)
    | "*" => pure (l * r)
    | "/" => pure (l.tdiv r)
    | "rem" => pure (l.tmod r)
    | "mod" =>
      let rem := l.tmod r
      pure (if rem == 0 || (rem < 0) == (r < 0) then rem else rem + r)
    | "minimum" => pure (min l r)
    | "maximum" => pure (max l r)
    | _ => throw s!"unsupported arithmetic operation {op}"
  if op == "/" && a matches .number _ then return scalarQuotient signed width l n
  if ["rem", "mod"].contains op && (b matches .number _) && !fits signed width n then
    -- Preserve the sign when the package narrows a wider intermediate.
    let bits := if signed then bit (if n < 0 then .one else .zero) :: encode (width - 1) n
      else encode width n
    let what := if op == "mod" then "Modulus" else "Remainder"
    return {value := .array bits, message := some s!"NUMERIC_STD.\"{op}\": {what} Truncated"}
  return {value := .array (encode width n), message := conversionWarning}

/-- Arithmetic on normalized elements. Widths, bit significance and
signedness are independent of the original enumeration encoding. -/
private def compute (op : String) (signed : Bool) (result : TypeId) (args : List Value)
    (bounds : Option Indexing) : Except String Outcome := do
  match op, args with
  | "to_signed", [n, size] | "to_unsigned", [n, size] => convert signed (← number n) (← width size)
  | "to_integer", [.array xs] => toInteger signed xs
  | "resize", [.array xs, size] => return {value := .array (resize signed xs (← width size))}
  | "to_01", [.array [], _] =>
    let empty := if signed then "NAS" else "NAU"
    return {value := .array [], message := some s!"NUMERIC_STD.TO_01: null detected, returning {empty}"}
  | "std_match", [a,b] => stdMatch a b
  | "find_leftmost", [.array xs,key] | "find_rightmost", [.array xs,key] =>
    findIndex xs (← level key) (op == "find_rightmost") bounds
  | _, [.array xs, .number n] =>
    if ["shift_left", "shift_right", "rotate_left", "rotate_right", "sla", "sra",
        "sll", "srl", "rol", "ror"].contains op then
      return ← shift op signed xs n.num
    arithmetic op signed args
  | _, _ =>
    if ["not", "and", "nand", "or", "nor", "xor", "xnor", "to_01", "to_x01",
        "to_x01z", "to_ux01", "is_x", "to_string", "to_hstring", "to_ostring"].contains op then
      let some value := logicOperation op signed result args | throw "invalid vector operands"
      return {value}
    arithmetic op signed args

/-- BIT uses positions 0 and 1, which denote U and X in STD_ULOGIC.
Translate only scalar and vector operands. Integer arguments retain their values. -/
private def liftBit (value : Value) : Except String Value := do
  match value with
  | .enumeration 0 => return bit .zero
  | .enumeration 1 => return bit .one
  | _ => throw "invalid NUMERIC_BIT element"

/-- Require a binary result before returning to STANDARD.BIT. -/
private def lowerBit (value : Value) : Except String Value := do
  match ← level value with
  | .zero => return .enumeration 0
  | .one => return .enumeration 1
  | _ => throw "nonbinary NUMERIC_BIT result"

/-- Execute a numeric overload. NUMERIC_BIT matching operators call their
ordinary relations, including the full-width comparison of integer operands.
Their BIT result shares the enumeration positions of BOOLEAN. -/
def evaluate (op : String) (input result : TypeId) (args : List Value)
    (bounds : Option Indexing := none) : Except String Outcome := do
  let twoState := Builtin.bitNumeric input || Builtin.bitNumeric result
  let signed := [Builtin.signed, Builtin.bitSigned].any fun t => input == t || result == t
  if !twoState then return ← compute op signed result args bounds
  let operands ← args.mapM fun arg => do
    match arg with
    | .array xs => return Value.array (← xs.mapM liftBit)
    | .number _ => return arg
    | _ => liftBit arg
  let matching := op.startsWith "?"
  let operation := if matching then (op.drop 1).toString else op
  let outcome ← compute operation signed result operands bounds
  let value ← if Builtin.bitNumeric result then do
      let .array xs := outcome.value | throw "expected a NUMERIC_BIT vector"
      -- The embedded DIVMOD body returns zeroes after its error assertion.
      if outcome.kind == .assertionError then pure (.array (List.replicate xs.length (.enumeration 0)))
      else pure (.array (← xs.mapM lowerBit))
    else if result == Builtin.bit && !matching then lowerBit outcome.value
    else pure outcome.value
  return {outcome with value, message := outcome.message.map (·.replace "NUMERIC_STD." "NUMERIC_BIT.")}

end LeanVHDL.ResolvedCore.Semantic.Numeric
