/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Catalog

/-!
# Verilog interfaces for elaborated VHDL ports

The interface groups the checked Boolean lanes of each port in VHDL
declaration order. A vector keeps its declared bounds. Records contribute
named fields and nested arrays contribute one port per outer position.
Connections still use net identities, even when actual and formal ranges
have opposite directions.
-/

namespace LeanVHDL.CircuitIR.Netlist.Verilog

open ResolvedCore Semantic.Concurrent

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
def identifier (name : String) : String :=
  if name.toList.all (fun c => c.isAlphanum || c == '_') then
    if reserved.contains name then "_vhdl_" ++ name else name
  else "_ext_" ++ String.intercalate "_" (name.toList.map (toString ·.toNat))

/-- A composite port has one bit per leaf in VHDL left-to-right order. -/
def portName (info : PortInfo) : String :=
  info.selection.foldl (fun name i => name ++ s!"__{i}") (identifier info.name)

/-- A scalar or packed Verilog port, in left-to-right connection order. -/
structure Port (n : Nat) where
  /-- Legal Verilog name, including any enclosing record fields. -/
  name : String
  /-- True for inputs. Outputs and buffers both drive the caller. -/
  input : Bool
  /-- Left and right indices, including singleton vector bounds. -/
  bounds : Option (Int × Int)
  /-- One checked net per bit, starting with the leftmost bit. -/
  pins : List (Fin n)
  /-- Formal object and ordinal selection per bit. Private links have none. -/
  formals : List (Nat × List Nat) := []
  /-- Root pad driven by both an internal equation and the environment. -/
  bidirectional : Bool := false

/-- Print an ANSI port with explicit net kind and direction. -/
def Port.declaration (port : Port n) : String :=
  let dir := if port.bidirectional then "inout" else if port.input then "input" else "output"
  let range := match port.bounds with
    | none => ""
    | some (l,r) => s!" [{l}:{r}]"
  s!"  {dir} wire{range} {port.name}"

/-- Associate each lane with its local Verilog reference. -/
def Port.bits (port : Port n) : List (Fin n × String) :=
  port.pins.zipIdx.map fun (pin,i) =>
    match port.bounds with
    | none => (pin, port.name)
    | some (l,r) =>
      let index := if l ≤ r then l + i else l - i
      (pin, s!"{port.name}[{index}]")

/-- The catalogue contains every alias of a leaf. Index it once for all
modules. Traversing nets backwards lets us prepend lanes in encoding order. -/
abbrev LaneIndex (n : Nat) := Std.HashMap (Nat × List Nat) (List (Fin n))

/-- Collect the ordered lanes of each object and ordinal path. -/
def laneIndex (p : Program) : LaneIndex p.nets.size := Id.run do
  let mut table : LaneIndex p.nets.size := {}
  for pin in (List.finRange p.nets.size).reverse do
    for v in p.nets[pin].views do
      unless v.role.accepts (v.info.mode == .in_) do continue
      let key := (v.leaf.object.index, v.leaf.path)
      table := table.insert key (pin :: table.getD key [])
  return table

/-- Project the path of a single VHDL leaf. Only the last dimension of
an array of single-bit elements can be expressed by a Verilog range. -/
private def projection (lib : Semantic.Library) (width : Nat) (name : String)
    (sub : SubtypeInstance) (path : List Nat) : Result (String × Option (Int × Int)) := do
  let mut label := name
  let mut s := sub
  let mut dims := s.indices
  for (pos,i) in path.zipIdx do
    if let b :: rest := dims then
      if i + 1 == path.length && width == 1 then
        let some l := Semantic.rank? b.left | Lowering.fail "missing left port bound"
        let some r := Semantic.rank? b.right | Lowering.fail "missing right port bound"
        return (label, some (l,r))
      label := label ++ s!"__{pos}"
      dims := rest
      if rest.isEmpty then
        let some elem := s.components.head? | Lowering.fail "missing port element"
        s := elem
        dims := elem.indices
    else
      let .record fields := lib.types[s.type.template.index]!.shape
        | Lowering.fail "missing port record"
      let some (field,_) := fields[pos]? | Lowering.fail "missing record field"
      let some child := s.components[pos]? | Lowering.fail "missing port field subtype"
      label := label ++ "__" ++ identifier (← lib.names.getDeclaration field).name.spelling
      s := child
      dims := child.indices
  return (label, if width == 1 then none else some (Int.ofNat (width - 1),0))

/-- Adjacent leaves of the same vector form one port. Accumulate in
reverse order to keep long vectors linear in the number of bits. -/
private def group (d : Semantic.Concurrent.Design) (index : LaneIndex n) (info : PortInfo) :
    Result (List (Port n)) := do
  let some obj := info.source | Lowering.fail "missing port object" info.origin
  let some sub := info.subtype | Lowering.fail "missing port subtype" info.origin
  unless [.in_, .out, .buffer, .inout].contains info.mode do
    Lowering.fail "unsupported hierarchical port mode" info.origin
  let mut ports : List (Port n) := []
  for leaf in ← objectLeaves d obj do
    let some bits := index[(obj.index,leaf.path)]? | Lowering.fail "missing port lane" info.origin
    let (name,bounds) ← projection d.program.behavior.library bits.length
      (identifier info.name) sub leaf.path
    let keys := bits.zipIdx.map fun (_,i) =>
      (obj.index, if bits.length == 1 then leaf.path else leaf.path ++ [i])
    match ports with
    | last :: tail =>
      if last.name == name then
        let merged := {last with
          pins := bits.reverse ++ last.pins
          formals := keys.reverse ++ last.formals}
        ports := merged :: tail
        continue
    | [] => pure ()
    ports := ⟨name,info.mode == .in_,bounds,bits.reverse,keys.reverse,false⟩ :: ports
  return ports.reverse.map fun port =>
    {port with pins := port.pins.reverse, formals := port.formals.reverse}

/-- Two input formals can have the same actual. Resolve direct reads by
their source selection so the definition also applies to untied instances. -/
def formalNames (ports : List (Port n)) : Std.HashMap (Nat × List Nat) String := Id.run do
  let mut names : Std.HashMap (Nat × List Nat) String := {}
  for port in ports do
    unless port.input do continue
    for key in port.formals, (_,name) in port.bits do names := names.insert key name
  return names

/-- Recover the complete interface, including unused ports and output buffers. -/
def interfacePorts (index : LaneIndex n) (source : Source.Snapshot) : Result (List (Port n)) := do
  let groups ← source.ports.toList.mapM (group source.resolved.design index)
  let ports := groups.flatten
  let labels := ports.map (·.name)
  if labels.eraseDups.length != labels.length then
    Lowering.fail "duplicate Verilog port name" source.info.origin
  return ports

end LeanVHDL.CircuitIR.Netlist.Verilog
