/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Machine
import LeanVHDL.CircuitIR.Netlist.Hierarchy
import LeanVHDL.CircuitIR.Netlist.Banks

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

/-- Verilog keywords that can occur as VHDL basic identifiers. Include
SystemVerilog keywords so that readers in either language mode accept the file. -/
private def reserved : List String :=
  ("accept_on alias always always_comb always_ff always_latch and assert assign assume " ++
   "automatic before begin bind bins binsof bit break buf bufif0 bufif1 byte case casex " ++
   "casez cell chandle checker class clocking cmos config const constraint context continue " ++
   "cover covergroup coverpoint cross deassign default defparam design disable dist do edge " ++
   "else end endcase endchecker endclass endclocking endconfig endfunction endgenerate " ++
   "endgroup endinterface endmodule endpackage endprimitive endprogram endproperty endspecify " ++
   "endsequence endtable endtask enum event eventually expect export extends extern final " ++
   "first_match for force foreach forever fork forkjoin function generate genvar global " ++
   "highz0 highz1 if iff ifnone ignore_bins illegal_bins implements implies import incdir " ++
   "include initial inout input inside instance int integer interconnect interface intersect " ++
   "join join_any join_none large let liblist library local localparam logic longint " ++
   "macromodule matches medium modport module nand negedge nettype new nexttime nmos nor " ++
   "noshowcancelled not notif0 notif1 null or output package packed parameter pmos posedge " ++
   "primitive priority program property protected pull0 pull1 pulldown pullup pulsestyle_ondetect " ++
   "pulsestyle_onevent pure rand randc randcase randsequence rcmos real realtime ref reg " ++
   "reject_on release repeat restrict return rnmos rpmos rtran rtranif0 rtranif1 s_always " ++
   "s_eventually s_nexttime s_until s_until_with scalared sequence shortint shortreal " ++
   "showcancelled signed small solve specify specparam static string strong strong0 strong1 " ++
   "struct super supply0 supply1 sync_accept_on sync_reject_on table tagged task this " ++
   "throughout time timeprecision timeunit tran tranif0 tranif1 tri tri0 tri1 triand trior " ++
   "trireg type typedef union unique unique0 unsigned until until_with untyped use uwire var " ++
   "vectored virtual void wait wait_order wand weak weak0 weak1 while wildcard wire with " ++
   "within wor xnor xor").splitOn " "

/-- Basic names cannot start with an underscore or contain two adjacent
underscores. Reserve those spellings for generated names and ordinal paths.
Encode extended names in decimal to avoid injecting source text into Verilog. -/
private def identifier (name : String) : String :=
  if name.toList.all (fun c => c.isAlphanum || c == '_') then
    if reserved.contains name then "_vhdl_" ++ name else name
  else "_ext_" ++ String.intercalate "_" (name.toList.map (toString ·.toNat))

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
  /-- Apply the proved local rewrites before printing the equation. -/
  optimize : Bool := false

/-- Append one indented module item. -/
private def emit (line : String) : StateM ModuleBody Unit :=
  modify fun s => {s with lines := s.lines.push ("  " ++ line)}

/-- Supply the requested output or allocate a temporary for a nested formula. -/
private def destination (target : Option String) : StateM ModuleBody String := do
  if let some name := target then return name
  let i := (← get).next
  modify fun s => {s with next := i + 1}
  emit s!"wire _tmp{i};"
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
  let decl := s!"wire{sign} [{width - 1}:0]"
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
  let key := "rom " ++ String.intercalate " " (literals ++ tests)
  if let some name := (← get).words[key]? then return name
  let name := s!"_rom{(← get).words.size}"
  let width := (rows.headD []).length
  let mut rhs := literals.getLast?.getD "1'bx"
  for (test,value) in (tests.zip literals).reverse do
    rhs := s!"{test} ? {value} : {rhs}"
  emit s!"wire [{width-1}:0] {name} = {rhs};"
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
  let key := s!"{repr spec.op} {lhs} {rhs}"
  if let some name := (← get).words[key]? then return name
  let name := s!"_word{(← get).words.size}"
  wordDriver spec width lhs rhs name
  modify fun s => {s with words := s.words.insert key name}
  return name

/-- Reuse an intermediate gate when several bits consume the same
calculation. Public targets keep their own explicit driver. -/
private def gateWire (target : Option String) (key : List String) (line : String → String) :
    StateM ModuleBody String := do
  if target.isNone then
    if let some previous := (← get).temporaries[key]? then return previous
  let out ← destination target
  emit (line out)
  if target.isNone then
    modify fun s => {s with temporaries := s.temporaries.insert key out}
  return out

/-- Lower a formula to primitive gates, using a conditional connection for
a multiplexer. The returned signal is a single bit or a sized constant. -/
private def lower (names : Std.HashMap Nat String) (target : Option String) :
    Formula n → StateM ModuleBody String
  | .constant bit => connect target (if bit then "1'b1" else "1'b0")
  | .read i _ => connect target (wire names i)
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
    gateWire target [primitive op,x,y] fun out => s!"{primitive op} ({out}, {x}, {y});"
  | .choose condition yes no => do
    let c ← lower names none condition
    let x ← lower names none yes
    let y ← lower names none no
    gateWire target ["mux",c,x,y] fun out => s!"assign {out} = {c} ? {x} : {y};"

/-- Lower one complete equation after optional constant folding. -/
private def equation (names : Std.HashMap Nat String) (target : Option String)
    (value : Formula n) : StateM ModuleBody String := do
  lower names target (if (← get).optimize then value.simplify else value)

/-- Only internal targets require another declaration after the port list. -/
private def drive (names : Std.HashMap Nat String) (net : Fin n) (value : Formula n) :
    StateM ModuleBody Unit := do
  let out := wire names net
  unless names.contains net.val do emit s!"wire {out};"
  discard (equation names (some out) value)

/-- Keep the private storage variable separate from the public output wire.
An unknown VHDL initial value leaves the Verilog register uninitialized. -/
private def declareCell (names : Std.HashMap Nat String) (cell : Cell n) : StateM ModuleBody Unit := do
  let pin := cell.gate.target
  let out := wire names pin
  let init := match cell.initial with
    | none => ""
    | some bit => if bit then " = 1'b1" else " = 1'b0"
  unless names.contains pin.val do emit s!"wire {out};"
  emit s!"reg _state{pin.val}{init};"
  emit s!"assign {out} = _state{pin.val};"

/-- Verilog event control for the asserting transition of a pin. -/
private def event (names : Std.HashMap Nat String) (c : Control n) : String :=
  (if c.high then "posedge " else "negedge ") ++ wire names c.pin

/-- A latch follows D while enabled. All flip-flops use nonblocking
assignments so cascaded registers sample the same pre-edge state. -/
private def updateCell (names : Std.HashMap Nat String) (cell : Cell n) : StateM ModuleBody Unit := do
  let q := s!"_state{cell.gate.target.val}"
  let data ← equation names none cell.gate.expression
  let en ← equation names none cell.enable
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
private def memoryLane (mem : Memory n) (row col : Nat) : String :=
  s!"_ram{mem.source.index}[{row}][{mem.width - 1 - col}]"

/-- Preserve independent unknown initial lanes by initializing only the
specified bits. All consumers still read the corresponding named Q wires. -/
private def declareMemory (names : Std.HashMap Nat String) (mem : Memory n) :
    StateM ModuleBody Unit := do
  emit s!"reg [{mem.width-1}:0] _ram{mem.source.index} [0:{mem.rows.length-1}];"
  for (row,i) in mem.rows.zipIdx do
    for (cell,j) in row.zipIdx do
      let q := memoryLane mem i j
      let pin := cell.gate.target
      let out := wire names pin
      unless names.contains pin.val do emit s!"wire {out};"
      emit s!"assign {out} = {q};"
      if let some bit := cell.initial then
        let value := if bit then "1'b1" else "1'b0"
        emit s!"initial {q} = {value};"

/-- All decoded writes share a sampling event. Generate their combinational
logic outside the event block before issuing the nonblocking updates. -/
private def updateMemory (names : Std.HashMap Nat String) (mem : Memory n) :
    StateM ModuleBody Unit := do
  let mut writes := #[]
  for (row,i) in mem.rows.zipIdx do
    for (cell,j) in row.zipIdx do
      let data ← equation names none cell.gate.expression
      let en ← equation names none cell.enable
      let q := memoryLane mem i j
      writes := writes.push s!"  if ({en}) {q} <= {data};"
  emit s!"always @({event names mem.clock}) begin"
  for line in writes do emit line
  emit "end"

/-- Each child is specialized independently, including its generic actuals. -/
private def moduleName (part : Hierarchy.Part n) : String :=
  s!"_entity{part.id.index}_{identifier part.entity}"

/-- Internal interfaces use global wire identities to connect aliased ports. -/
private def childHeader (part : Hierarchy.Part n) : String :=
  let decl := fun dir (pin : Fin n) => s!"  {dir} wire _net{pin.val}"
  let ports := part.inputs.map (decl "input") ++ part.outputs.map (decl "output")
  s!"module {moduleName part} (\n" ++ String.intercalate ",\n" ports ++ "\n);"

/-- Connect a child by name after the parent has declared all its nets. -/
private def instanceLine (names : Std.HashMap Nat String) (part : Hierarchy.Part n) : String :=
  let args := (part.inputs ++ part.outputs).map fun pin => s!"._net{pin.val}({wire names pin})"
  s!"{moduleName part} _u{part.id.index} (" ++ String.intercalate ", " args ++ ");"

/-- Drive each checked net once. Global constants and public port aliases
belong to the root, including when a child consumes the constant. -/
private def body (p : Program) (count : Nat) (part : Hierarchy.Part p.nets.size)
    (children : List (Hierarchy.Part p.nets.size)) : StateM ModuleBody Unit := do
  let root := part.parent.isNone
  let names := if root then netNames p count else
    (part.inputs ++ part.outputs).foldl (fun map pin =>
      map.insert pin.val s!"_net{pin.val}") ({} : Std.HashMap Nat String)
  for child in children do
    for pin in child.outputs do
      unless names.contains pin.val do emit s!"wire _net{pin.val};"
  let memories := inferMemories p.source.design part.cells
  let other := part.cells.filter fun cell =>
    !memories.any (fun m => cell.gate.output.source == some m.source)
  for mem in memories do declareMemory names mem
  for cell in other do declareCell names cell
  if root then
    for (net, bit) in p.seeds do drive names net (.constant bit)
  for gate in part.gates do drive names gate.target gate.expression
  for mem in memories do updateMemory names mem
  for cell in other do updateCell names cell
  for child in children do emit (instanceLine names child)
  if root then
    for port in p.outputs do
      let name := portName port.info
      let driver := wire names port.net
      if name != driver then emit s!"assign {name} = {driver};"

/-- The flat and hierarchical modes share gate, state and port emission. -/
private def render (m : Machine) (hierarchical optimize : Bool) : Result String := do
  let p := m.logic.program
  let flat : Hierarchy.Part p.nets.size := {
    id := p.source.design.root, parent := none, entity := p.info.entity
    inputs := [], outputs := [], gates := p.gates, cells := m.cells }
  let parts ← if hierarchical then Hierarchy.parts m else pure [flat]
  let mut modules := #[]
  for part in parts do
    let children := parts.filter (·.parent == some part.id)
    let start := if part.parent.isNone then header p m.inputCount else childHeader part
    let lines := ((body p m.inputCount part children).run {optimize}).2.lines
    modules := modules.push (String.intercalate "\n" ([start] ++ lines.toList ++ ["endmodule", ""]))
  return String.intercalate "\n" modules.toList

end Verilog

/-- Emit generic RTL. Hierarchical export keeps one module per elaborated
entity. Optimization applies only the proved local equation rewrites. -/
def Machine.toVerilog (machine : Machine) (hierarchical := false) (optimize := false) :
    Result String := do
  Verilog.check machine.logic.program
  for cell in machine.cells do
    for a in cell.gate.assignments do Verilog.checkAssignment a
  Verilog.render machine hierarchical optimize

/-- Export a stateless checked circuit through the shared Verilog emitter. -/
def Checked.toVerilog (checked : Checked) : Result String :=
  Machine.toVerilog ⟨checked, []⟩

/-- Synthesize files in analysis order. Generic actuals are VHDL associations
in the top entity's context. All diagnostics use the original source locations. -/
def synthesizeFiles (files : List SourceFile) (top : Semantic.Concurrent.Top)
    (genericMap : Option String := none) (hierarchical := false) (optimize := false)
    (encoding := StateEncoding.binary) : Except String String := do
  let machine ← Machine.compile files top genericMap encoding
  (machine.toVerilog hierarchical optimize).mapError (SourceFile.formatDiagnostics files top.entity)

end LeanVHDL.CircuitIR.Netlist
