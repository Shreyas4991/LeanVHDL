/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Evaluate

/-!
# Structural Verilog for combinational VHDL designs

The exporter builds one flat Verilog module from a checked Boolean network.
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
private def header (p : Program) : String :=
  let ports := (p.inputs.toList ++ p.outputs.toList).map (·.info)
  let order := fun (i : PortInfo) => (i.source.map (·.index)).getD 0
  let lines := (ports.mergeSort (fun a b => order a ≤ order b)).map fun info =>
    let dir := if info.mode == .in_ then "input" else "output"
    s!"  {dir} wire {portName info}"
  let name := identifier p.info.entity
  if lines.isEmpty then s!"module {name} ();"
  else s!"module {name} (\n" ++ String.intercalate ",\n" lines ++ "\n);"

/-- Prefer a public name when a net crosses the module boundary. Additional
output aliases are connected to the same wire by continuous assignments. -/
private def netNames (p : Program) : Std.HashMap Nat String := Id.run do
  let mut names := {}
  for port in p.inputs ++ p.outputs do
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

/-- Lower a formula to primitive gates, using a conditional connection for
a multiplexer. The returned signal is a single bit or a sized constant. -/
private def lower (names : Std.HashMap Nat String) (target : Option String) :
    Formula n → StateM ModuleBody String
  | .constant bit => connect target (if bit then "1'b1" else "1'b0")
  | .read i _ => connect target (wire names i)
  | .not a => do
    let x ← lower names none a
    let out ← destination target
    emit s!"not ({out}, {x});"
    return out
  | .binary op a b => do
    let x ← lower names none a
    let y ← lower names none b
    let out ← destination target
    emit s!"{primitive op} ({out}, {x}, {y});"
    return out
  | .choose condition yes no => do
    let c ← lower names none condition
    let x ← lower names none yes
    let y ← lower names none no
    let out ← destination target
    emit s!"assign {out} = {c} ? {x} : {y};"
    return out

/-- Only internal targets require another declaration after the port list. -/
private def drive (names : Std.HashMap Nat String) (net : Fin n) (value : Formula n) :
    StateM ModuleBody Unit := do
  let out := wire names net
  unless names.contains net.val do emit s!"wire {out};"
  discard (lower names (some out) value)

/-- Drive each checked net once, then connect any remaining output aliases. -/
private def body (p : Program) : StateM ModuleBody Unit := do
  let names := netNames p
  for (net, bit) in p.seeds do drive names net (.constant bit)
  for gate in p.gates do drive names gate.target gate.expression
  for port in p.outputs do
    let name := portName port.info
    let driver := wire names port.net
    if name != driver then emit s!"assign {name} = {driver};"

end Verilog

/-- Export the checked two-state combinational circuit as a flat Verilog
module. Preserve diagnostic origins for clients that have the VHDL sources. -/
def Checked.toVerilog (checked : Checked) : Result String := do
  let p := checked.program
  Verilog.check p
  let lines := ((Verilog.body p).run {}).2.lines
  return String.intercalate "\n" ([Verilog.header p] ++ lines.toList ++ ["endmodule", ""])

/-- Synthesize files in analysis order. Generic actuals are VHDL associations
in the top entity's context. All diagnostics use the original source locations. -/
def synthesizeFiles (files : List SourceFile) (top : Semantic.Concurrent.Top)
    (genericMap : Option String := none) : Except String String := do
  let mapping := genericMap.map fun actuals => {entity := top.entity, library := top.library, actuals : Units.RootMap}
  let format := SourceFile.formatDiagnostics files top.entity
  let index ← (indexFiles files mapping).mapError format
  let design ← (Semantic.Concurrent.elaborateIndex index top).mapError format
  let checked ← (generate design).mapError format
  checked.toVerilog.mapError format

end LeanVHDL.CircuitIR.Netlist
