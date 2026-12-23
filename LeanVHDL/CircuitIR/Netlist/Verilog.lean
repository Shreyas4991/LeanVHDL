/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Machine
import LeanVHDL.CircuitIR.Netlist.Modules
import LeanVHDL.CircuitIR.Netlist.Banks
import LeanVHDL.CircuitIR.Netlist.Specialize

/-!
# Verilog for combinational logic, latches and flip-flops

The exporter builds flat or hierarchical Verilog from a checked Boolean network
and its storage cells. Transparent and edge-triggered assignments have
separate update rules and share the same data and enable equations.
Ports retain their VHDL declaration order. Each connected net has one driver,
even when several VHDL port associations name it. The exporter checks the
original assignments before emitting gates so that simulation delays and
undriven initial values cannot silently become logic.
-/

namespace LeanVHDL.CircuitIR.Netlist

open ResolvedCore

namespace Verilog

/-- Report the original VHDL location of an unsupported synthesis construct. -/
private def reject (origin : Origin) (message : String) : Result Unit :=
  .error [{code := .unsupported, origin, message := "Verilog synthesis: " ++ message}]

/-- Inspect every branch, including equal-valued branches collapsed by extraction. -/
private def checkAssignment (a : Assignment) : Result Unit := do
  if let some delay := a.transaction.after then
    reject delay.origin "explicit AFTER delays are unsupported"
  match a.mode with
  | .transport => reject a.target.origin "TRANSPORT delay mode is unsupported"
  | .inertial (some time) => reject time.origin "REJECT time is unsupported"
  | .inertial none => pure ()

/-- Extraction uses the same initial-value table for static port actuals
and undriven signals. Only an explicit, evaluable input association justifies
a constant driver. Check the actual in its caller's scope. -/
private def checkSeed (design : Semantic.Concurrent.Design) (source : View) : Result Unit := do
  let info := source.info
  let some obj := design.objects[source.leaf.object.index]?
    | reject info.origin "missing source object for constant connection"
  if info.mode == .in_ then
    if let some actual := obj.actual then
      if actual.expression.staticness != .dynamic then
        discard (Semantic.Concurrent.evaluate design actual.owner actual.expression)
        return
  reject info.origin s!"undriven net '{info.path}' depends on an initial value"

/-- Reject conversions and source behavior the Boolean network cannot represent. -/
private def check (p : Program) : Result Unit := do
  if let some port := p.source.design.converted[0]? then
    let some obj := p.source.design.objects[port.formal.index]?
      | reject p.info.origin "missing port object for conversion"
    let decl ← p.source.design.program.behavior.library.names.getDeclaration obj.declaration
    reject decl.origin "port conversions require separate logic"
  for gate in p.gates do
    for a in gate.assignments do checkAssignment a
  for (net, _) in p.seeds do checkSeed p.source.design p.nets[net].source

/-- A composite port has one bit per leaf in VHDL left-to-right order. -/
private def portName (info : PortInfo) : String :=
  info.selection.foldl (fun name i => name ++ s!"__{i}") (identifier info.name)

/-- Merge the input and output lists back into declaration order. Stable
sorting keeps nested ordinal paths in their original traversal order. -/
private def header (p : Program) (count : Nat) : String :=
  let ports := ((p.inputs.toList.take count) ++ p.outputs.toList).map (·.info)
  let order := fun (i : PortInfo) => (i.source.map (·.index)).getD 0
  let lines := (ports.mergeSort (fun a b => order a ≤ order b)).map fun info =>
    let dir := if info.mode == .in_ then "input" else "output"
    s!"  {dir} wire {portName info}"
  let name := identifier p.info.entity
  if lines.isEmpty then s!"module {name} ();"
  else s!"module {name} (\n" ++ String.intercalate ",\n" lines ++ "\n);"

/-- Prefer a public name when a net crosses the module boundary. Additional
output aliases are connected to the same wire by continuous assignments. -/
private def netNames (p : Program) (count : Nat) : Std.HashMap Nat String := Id.run do
  let mut names := {}
  for port in p.inputs.take count ++ p.outputs do
    names := names.insertIfNew port.net.val (portName port.info)
  return names

/-- Internal wires use the checked net index, independent of source spelling. -/
private def wire (names : Std.HashMap Nat String) (i : Fin n) : String :=
  names.getD i.val s!"_net{i.val}"

/-- Each intermediate gate introduces a wire before its first use. -/
private structure ModuleBody where
  /-- Continuous assignments, primitive instances and net declarations in dependency order. -/
  lines : Array String := #[]
  /-- Next unused intermediate wire number. -/
  next : Nat := 0
  /-- A single temporary per distinct nested gate within a module. -/
  temporaries : Std.HashMap (List String) String := {}
  /-- All result bits of a word share one arithmetic expression. -/
  words : Std.HashMap String String := {}
  /-- Direct reads preserve the particular formal used by the source expression. -/
  formals : Std.HashMap (Nat × List Nat) String := {}
  /-- Nets whose driving stages must remain distinct. -/
  keep : Std.HashSet Nat := {}
  /-- Protected driver currently being printed. -/
  isolated : Option Nat := none
  /-- Share matching equations across driver targets. -/
  optimize : Bool := false

/-- Append one indented module item. -/
private def emit (line : String) : StateM ModuleBody Unit :=
  modify fun s => {s with lines := s.lines.push ("  " ++ line)}

/-- Supply the requested output or allocate a temporary for a nested formula. -/
private def destination (target : Option String) : StateM ModuleBody String := do
  if let some name := target then return name
  let i := (← get).next
  modify fun s => {s with next := i + 1}
  emit s!"{wireConstraint (← get).isolated.isSome}wire _tmp{i};"
  return s!"_tmp{i}"

/-- Equality and inequality on strong binary inputs are XNOR and XOR. -/
private def primitive : Binary → String
  | .and => "and"
  | .nand => "nand"
  | .or => "or"
  | .nor => "nor"
  | .xor | .ne => "xor"
  | .xnor | .eq => "xnor"

/-- References and literals can be connected directly to a primitive input. -/
private def connect (target : Option String) (value : String) : StateM ModuleBody String := do
  if let some name := target then
    emit s!"assign {name} = {value};"
    return name
  return value

/-- Make sign extension explicit, independent of Verilog context sizing. -/
private def packed (signed : Bool) (width : Nat) (bits : List String) : String :=
  let fill := if signed then bits.headD "1'b0" else "1'b0"
  let value := "{" ++ String.intercalate ", " (List.replicate (width - bits.length) fill ++ bits) ++ "}"
  if signed then "$signed(" ++ value ++ ")" else value

/-- Verilog % implements REM. Signed MOD needs one correction when the
nonzero remainder and the divisor have different signs. -/
private def wordDriver (spec : WordSpec) (width : Nat) (lhs rhs out : String) :
    StateM ModuleBody Unit := do
  let sign := if spec.signed then " signed" else ""
  let decl := s!"{wireConstraint (← get).isolated.isSome}wire{sign} [{width - 1}:0]"
  let some op := (match spec.op with
    | .lookup _ => none
    | .product => some "*"
    | .quotient => some "/"
    | .remainder | .modulus => some "%") | return
  if spec.op == .modulus && spec.signed then
    let r := out ++ "_rem"
    let d := out ++ "_divisor"
    emit s!"{decl} {d} = {rhs};"
    emit s!"{decl} {r} = {lhs} % {d};"
    let test := s!"({r} != 0 && {r}[{width-1}] != {d}[{width-1}])"
    emit s!"{decl} {out} = {test} ? {r} + {d} : {r};"
  else emit s!"{decl} {out} = {lhs} {op} {rhs};"

/-- Emit the constant contents once. The decoder order is independent
of the source array direction and may cover a subrange of the object. -/
private def romWire (rows : List (List Bool)) (tests : List String) : StateM ModuleBody String := do
  let literals := rows.map fun row =>
    s!"{row.length}'b" ++ String.ofList (row.map fun bit => if bit then '1' else '0')
  let key := s!"{(← get).isolated} rom " ++ String.intercalate " " (literals ++ tests)
  if let some name := (← get).words[key]? then return name
  let name := s!"_rom{(← get).words.size}"
  let width := (rows.headD []).length
  let mut rhs := literals.getLast?.getD "1'bx"
  for (test,value) in (tests.zip literals).reverse do
    rhs := s!"{test} ? {value} : {rhs}"
  emit s!"{wireConstraint (← get).isolated.isSome}wire [{width-1}:0] {name} = {rhs};"
  modify fun s => {s with words := s.words.insert key name}
  return name

/-- The cache is local to one module. Its key includes sign, operator,
operand order and all explicit extension bits. -/
private def wordWire (spec : WordSpec) (inputs : List String) : StateM ModuleBody String := do
  if let .lookup rows := spec.op then return ← romWire rows inputs
  let (a,b) := spec.operands (fun bit => if bit then "1'b1" else "1'b0") inputs
  let width := max spec.width (max a.length b.length)
  let lhs := packed spec.signed width a
  let rhs := packed spec.signed width b
  let key := s!"{(← get).isolated} {repr spec.op} {lhs} {rhs}"
  if let some name := (← get).words[key]? then return name
  let name := s!"_word{(← get).words.size}"
  wordDriver spec width lhs rhs name
  modify fun s => {s with words := s.words.insert key name}
  return name

/-- Hash-cons driven and nested gates only within the current module.
An isolated driver neither supplies nor consumes a shared expression. -/
private def gateWire (target : Option String) (key : List String) (line : String → String) :
    StateM ModuleBody String := do
  let isolated := (← get).isolated.isSome
  let share := !isolated && (target.isNone || (← get).optimize)
  if share then
    if let some previous := (← get).temporaries[key]? then return ← connect target previous
  let out ← destination target
  emit (wireConstraint isolated ++ line out)
  if share then modify fun s => {s with temporaries := s.temporaries.insert key out}
  return out

/-- Lower a formula to primitive gates, using a conditional connection for
a multiplexer. The returned signal is a single bit or a sized constant. -/
private def lower (names : Std.HashMap Nat String) (target : Option String) :
    Formula n → StateM ModuleBody String
  | .constant bit => connect target (if bit then "1'b1" else "1'b0")
  | .read i info => do
    let formals := (← get).formals
    let ref := info.source.bind fun obj => formals[(obj.index,info.selection)]?
    let signal := ref.getD (wire names i)
    if let some out := target then
      if (← get).isolated.isSome then
        emit s!"{wireConstraint true}buf ({out}, {signal});"
        return out
    connect target signal
  | .word spec i m args => do
    let inputs ← (List.finRange m).mapM fun j => lower names none (args j)
    let name ← wordWire spec inputs
    connect target s!"{name}[{i}]"
  | .not a => do
    let x ← lower names none a
    gateWire target ["not",x] fun out => s!"not ({out}, {x});"
  | .binary op a b => do
    let x ← lower names none a
    let y ← lower names none b
    -- All binary primitives in the Boolean IR are commutative.
    let key := if (← get).optimize && y < x then [primitive op,y,x] else [primitive op,x,y]
    gateWire target key fun out => s!"{primitive op} ({out}, {x}, {y});"
  | .choose condition yes no => do
    let c ← lower names none condition
    let x ← lower names none yes
    let y ← lower names none no
    gateWire target ["mux",c,x,y] fun out => s!"assign {out} = {c} ? {x} : {y};"

/-- Select the preservation policy for every equation driving a bit. -/
private def equation (names : Std.HashMap Nat String) (pin : Fin n) (target : Option String)
    (value : Formula n) : StateM ModuleBody String := do
  modify fun s => {s with isolated := if s.keep.contains pin.val then some pin.val else none}
  lower names target value

/-- Only internal targets require another declaration after the port list. -/
private def drive (names : Std.HashMap Nat String) (net : Fin n) (value : Formula n) :
    StateM ModuleBody Unit := do
  let out := wire names net
  let attr := wireConstraint ((← get).keep.contains net.val)
  unless names.contains net.val do emit s!"{attr}wire {out};"
  discard (equation names net (some out) value)

/-- Keep the private storage variable separate from the public output wire.
An unknown VHDL initial value leaves the Verilog register uninitialized. -/
private def declareCell (names : Std.HashMap Nat String) (cell : Cell n)
    (slot : Nat) : StateM ModuleBody Unit := do
  let pin := cell.gate.target
  let out := wire names pin
  let init := match cell.initial with
    | none => ""
    | some bit => if bit then " = 1'b1" else " = 1'b0"
  unless names.contains pin.val do emit s!"wire {out};"
  emit s!"{wireConstraint ((← get).keep.contains pin.val)}reg _state{slot}{init};"
  emit s!"assign {out} = _state{slot};"

/-- Verilog event control for the asserting transition of a pin. -/
private def event (names : Std.HashMap Nat String) (c : Control n) : String :=
  (if c.high then "posedge " else "negedge ") ++ wire names c.pin

/-- A latch follows D while enabled. All flip-flops use nonblocking
assignments so cascaded registers sample the same pre-edge state. -/
private def updateCell (names : Std.HashMap Nat String) (cell : Cell n)
    (slot : Nat) : StateM ModuleBody Unit := do
  let q := s!"_state{slot}"
  let data ← equation names cell.gate.target none cell.gate.expression
  let en ← equation names cell.gate.target none cell.enable
  match cell.trigger with
  | .latch =>
    emit "always @* begin"
    emit s!"  if ({en}) {q} = {data};"
  | .edge clock reset =>
    let extra := reset.map (fun r => " or " ++ event names r.1) |>.getD ""
    emit s!"always @({event names clock}{extra}) begin"
    let guard := if cell.enable == .constant true then "" else s!"if ({en}) "
    if let some (pin,value) := reset then
      let test := (if pin.high then "" else "!") ++ wire names pin.pin
      let bit := if value then "1'b1" else "1'b0"
      emit s!"  if ({test}) {q} <= {bit};"
      emit s!"  else {guard}{q} <= {data};"
    else emit s!"  {guard}{q} <= {data};"
  emit "end"

/-- A row is numbered by VHDL ordinal. The decoder already accounted for
nonzero bounds and direction, so the exported array is always zero-based. -/
private def memoryLane (mem : Memory n) (slot row col : Nat) : String :=
  s!"_ram{slot}[{row}][{mem.width - 1 - col}]"

/-- Preserve independent unknown initial lanes by initializing only the
specified bits. All consumers still read the corresponding named Q wires. -/
private def declareMemory (names : Std.HashMap Nat String) (mem : Memory n) (slot : Nat) :
    StateM ModuleBody Unit := do
  let keep := (← get).keep
  let attr := wireConstraint (mem.rows.any fun row => row.any fun c => keep.contains c.gate.target.val)
  emit s!"{attr}reg [{mem.width-1}:0] _ram{slot} [0:{mem.rows.length-1}];"
  for (row,i) in mem.rows.zipIdx do
    for (cell,j) in row.zipIdx do
      let q := memoryLane mem slot i j
      let pin := cell.gate.target
      let out := wire names pin
      unless names.contains pin.val do emit s!"wire {out};"
      emit s!"assign {out} = {q};"
      if let some bit := cell.initial then
        let value := if bit then "1'b1" else "1'b0"
        emit s!"initial {q} = {value};"

/-- All decoded writes share a sampling event. Generate their combinational
logic outside the event block before issuing the nonblocking updates. -/
private def updateMemory (names : Std.HashMap Nat String) (mem : Memory n) (slot : Nat) :
    StateM ModuleBody Unit := do
  let mut writes := #[]
  for (row,i) in mem.rows.zipIdx do
    for (cell,j) in row.zipIdx do
      let data ← equation names cell.gate.target none cell.gate.expression
      let en ← equation names cell.gate.target none cell.enable
      let q := memoryLane mem slot i j
      writes := writes.push s!"  if ({en}) {q} <= {data};"
  emit s!"always @({event names mem.clock}) begin"
  for line in writes do emit line
  emit "end"

/-- Both export modes lower exactly the same state and data equations.
A hierarchical module numbers its private storage locally so an identical
instance can reuse the definition regardless of its position in the design. -/
private def body (d : Semantic.Concurrent.Design) (names : Std.HashMap Nat String)
    (part : Hierarchy.Part n) (hierarchical : Bool) : StateM ModuleBody Unit := do
  let memories := inferMemories d part.cells
  let other := part.cells.filter fun cell =>
    !memories.any (fun m => cell.gate.output.source == some m.source)
  let banks := memories.zipIdx.map fun (mem,i) =>
    (mem, if hierarchical then i else mem.source.index)
  let states := other.zipIdx.map fun (cell,i) =>
    (cell, if hierarchical then i else cell.gate.target.val)
  for (mem,i) in banks do declareMemory names mem i
  for (cell,i) in states do declareCell names cell i
  for (net,bit) in part.seeds do drive names net (.constant bit)
  for gate in part.gates do drive names gate.target gate.expression
  for (mem,i) in banks do updateMemory names mem i
  for (cell,i) in states do updateCell names cell i

/-- Scalar ports preserve the flat calling convention even when a protected
child must keep a separate module. -/
private def scalarPorts (p : Program) (count : Nat) : List (Port p.nets.size) :=
  let ports := p.inputs.toList.take count ++ p.outputs.toList
  let order := fun (b : Binding p.nets.size) => (b.info.source.map (·.index)).getD 0
  (ports.mergeSort (fun a b => order a ≤ order b)).map fun b =>
    let keys := b.info.source.toList.map (·.index,b.info.selection)
    ⟨portName b.info,b.info.mode == .in_,none,[b.net],keys⟩

/-- Select a flat or hierarchical layout before pruning. Even an implicit
hierarchy must retain explicitly protected instances. -/
private def partition (m : Machine) (hierarchical : Bool) (flatten : List String)
    (keep : Preservation) : Result (List (Hierarchy.Part m.logic.program.nets.size)) := do
  let p := m.logic.program
  if hierarchical || !flatten.isEmpty then return ← Hierarchy.parts m flatten keep.scopes
  let ports := scalarPorts p m.inputCount
  if keep.scopes.isEmpty then
    return [{id := p.source.design.root, parent := none, info := p.info, label := p.info.label
             ports, seeds := p.seeds, gates := p.gates, cells := m.cells}]
  let parts ← Hierarchy.parts m [] keep.scopes true
  return parts.map fun part => if part.parent.isNone then {part with ports} else part

/-- Flat export retains global wire numbering and the original port order. -/
private def renderFlat (m : Machine) (part : Hierarchy.Part m.logic.program.nets.size)
    (optimize : Bool) (keep : Std.HashSet Nat) : String := Id.run do
  let p := m.logic.program
  let names := netNames p m.inputCount
  let mut lines := ((body p.source.design names part false).run {optimize, keep}).2.lines
  for port in p.outputs do
    let name := portName port.info
    let driver := wire names port.net
    if name != driver then lines := lines.push s!"  assign {name} = {driver};"
  return String.intercalate "\n" (header p m.inputCount :: lines.toList ++ ["endmodule", ""])

/-- Inspect the original design before removing any gates or folding constants. -/
private def prepare (m : Machine) (optimize : Bool) (paths : List String) : Result Preservation := do
  check m.logic.program
  for cell in m.cells do
    for a in cell.gate.assignments do checkAssignment a
  Preservation.resolve m paths optimize

/-- Validate the original assignments and resolve constraints before selecting
boundaries. Export, schematic inspection and statistics use the same partition. -/
def plan (m : Machine) (hierarchical optimize : Bool) (flatten paths : List String) :
    Result (Preservation × List (Hierarchy.Part m.logic.program.nets.size)) := do
  let keep ← prepare m optimize paths
  return (keep, ← partition m hierarchical flatten keep)

/-- Use a single optimized schedule for both export modes. -/
private def render (m : Machine) (hierarchical optimize : Bool) (flatten paths : List String) :
    Result String := do
  let p := m.logic.program
  let (constraints,original) ← plan m hierarchical optimize flatten paths
  let keep := constraints.pins
  let parts := if optimize then (Optimization.run m keep original).1 else original
  if !hierarchical && flatten.isEmpty && constraints.scopes.isEmpty then
    let [flat] := parts | Lowering.fail "missing flat module"
    return renderFlat m flat optimize keep
  renderHierarchy parts p.info.entity keep fun names part =>
    let init := {optimize, keep, formals := formalNames part.ports : ModuleBody}
    ((body p.source.design names part true).run init).2.lines

end Verilog

/-- Inspect global equation counts before module-local sharing in the emitter. -/
def Machine.optimizationStats (machine : Machine) (hierarchical := false)
    (flatten : List String := []) (dontTouch : List String := []) : Result OptimizationStats := do
  let (keep,parts) ← Verilog.plan machine hierarchical true flatten dontTouch
  return (Optimization.run machine keep.pins parts).2

/-- Emit generic RTL. `flatten` inlines selected boundaries. `dontTouch`
retains complete subtrees and accepts `"*"` for the entire design. -/
def Machine.toVerilog (machine : Machine) (hierarchical := false) (optimize := false)
    (flatten : List String := []) (dontTouch : List String := []) : Result String :=
  Verilog.render machine hierarchical optimize flatten dontTouch

/-- Export a stateless checked circuit through the shared Verilog emitter. -/
def Checked.toVerilog (checked : Checked) : Result String :=
  Machine.toVerilog ⟨checked, []⟩

/-- Synthesize files in analysis order. Generic actuals are VHDL associations
in the top entity's context. All diagnostics use the original source locations. -/
def synthesizeFiles (files : List SourceFile) (top : Semantic.Concurrent.Top)
    (genericMap : Option String := none) (hierarchical := false) (optimize := false)
    (encoding := StateEncoding.binary) (flatten : List String := [])
    (dontTouch : List String := []) : Except String String := do
  let machine ← Machine.compile files top genericMap encoding
  (machine.toVerilog hierarchical optimize flatten dontTouch).mapError (SourceFile.formatDiagnostics files top.entity)

end LeanVHDL.CircuitIR.Netlist
