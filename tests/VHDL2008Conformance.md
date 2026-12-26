<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL-2008 conformance

[IEEE Std 1076-2008](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=9) · [Rules and test code](RuleCoverage.md) · [Audit findings](ConformanceAudit.md) · [Test reports](README.md) · [Bit strings and matching statements](BitStringsAndMatching.md) · [Differences with GHDL](../VHDL2008StandardVsGHDL.md)

**Tested** means examples exercise the topic. A passing example cannot establish
every rule in a clause.
**Out of scope** covers PSL and VHPI.
**Reference** marks background material with no separate implementation.

## 1. Scope and terminology

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 1.1 | Language scope | Reference | — |
| 1.2 | Purpose of VHDL | Reference | — |
| 1.3 | Terminology and conventions | Reference | — |

## 2. Normative references

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 2 | Standards cited by IEEE 1076-2008 | Reference | — |

## 3. Entities, architectures and configurations

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 3.1 | Design units and their relationships | Tested | [Unit model](../LeanVHDL/ResolvedCore/Units.lean#L55) |
| 3.2 | Entities and their interfaces | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/DesignUnits.lean#L25) · [Interfaces](../LeanVHDL/ResolvedCore/Index.lean#L727) |
| 3.3 | Architectures and their entities | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/DesignUnits.lean#L39) · [Architecture selection](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L470) |
| 3.4 | Configuration declarations | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/Specifications.lean#L130) · [Root entity](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L299) · [Binding rules](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L749) |

## 4. Subprograms and packages

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 4.1 | Functions, procedures and packages | Tested | [Subprogram model](../LeanVHDL/ResolvedCore/Semantic/Model.lean#L234) · [Declarations](../LeanVHDL/ResolvedCore/Index.lean#L817) |
| 4.2 | Function and procedure declarations | Tested | [Signatures](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1444) |
| 4.3 | Subprogram bodies | Tested | [Body analysis](../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L326) · [Execution](../LeanVHDL/Simulation/Subprogram.lean#L169) |
| 4.4 | Generic subprogram instances | Tested | [Instantiation](../LeanVHDL/ResolvedCore/Index.lean#L949) |
| 4.5 | Overloaded subprograms | Tested | [Profiles](../LeanVHDL/ResolvedCore/Names.lean#L241) · [Candidate selection](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2067) |
| 4.6 | Signal resolution functions | Tested | [Signature checks](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L894) · [Resolver binding](../LeanVHDL/Simulation/Network.lean#L52) |
| 4.7 | Package declarations | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/Declarations.lean#L224) · [Package binding](../LeanVHDL/ResolvedCore/Index.lean#L587) |
| 4.8 | Package bodies | Tested | [Nested scopes](../LeanVHDL/ResolvedCore/Index.lean#L861) · [Body lookup](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L336) · [Completion checks](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L803) |
| 4.9 | Generic package instances | Tested | [Instantiation](../LeanVHDL/ResolvedCore/Index.lean#L692) · [Nested bodies](../LeanVHDL/ResolvedCore/Index.lean#L861) · [Generic maps](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L317) |
| 4.10 | Agreement between declarations and bodies | Tested | [Subprograms](../LeanVHDL/ResolvedCore/Semantic/Conformance.lean#L89) · [Subtypes](../LeanVHDL/ResolvedCore/Semantic/Conformance.lean#L73) |

## 5. Types

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 5.1 | Type identity and classification | Tested | [Type model](../LeanVHDL/ResolvedCore/Semantic/Model.lean#L153) · [Instance identity](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean#L91) |
| 5.2 | Enumeration, integer, floating-point and physical types | Tested | [Type analysis](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L692) · [Bounds](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1096) · [Implicit extrema](../LeanVHDL/ResolvedCore/Index.lean#L354) |
| 5.3 | Arrays and records | Tested | [Element constraints](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L985) · [Aggregates](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2273) · [Constraints](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean#L1461) · [Nested bounds](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Constraints.lean#L22) · [Converted port ranges](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L214) · [Array extrema](../LeanVHDL/Standard/Operations.lean#L169) · [Reductions](../LeanVHDL/Simulation/Process.lean#L508) |
| 5.4 | Access types and designated objects | Tested | [Allocation](../LeanVHDL/Simulation/Access.lean#L24) · [Deallocation](../LeanVHDL/Simulation/Access.lean#L45) |
| 5.5 | File types and element transfers | Tested | [Element type mark](../LeanVHDL/VHDLFrontEnd/Parser/Declarations.lean#L158) · [Implicit operations](../LeanVHDL/ResolvedCore/Index.lean#L306) · [Transfers](../LeanVHDL/Simulation/Files.lean#L79) |
| 5.6 | Protected types and private state | Tested | [Declarations](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1376) · [Method calls](../LeanVHDL/Simulation/Objects.lean#L31) |
| 5.7 | String representations of values | Tested | [IMAGE](../LeanVHDL/Standard/ScalarText.lean#L38) · [TO_STRING](../LeanVHDL/Standard/ScalarText.lean#L103) · [REAL formats](../LeanVHDL/Standard/RealFormat.lean#L100) |

## 6. Declarations

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 6.1 | Declaration processing | Tested | [Indexing](../LeanVHDL/ResolvedCore/Index.lean#L1079) · [Analysis](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L505) |
| 6.2 | Type declarations and completion | Tested | [Definition](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L692) · [Type marks](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L876) |
| 6.3 | Subtype constraints and resolution | Tested | [Subtypes](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1013) · [Resolution](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L913) |
| 6.4 | Constants, signals, variables and files | Tested | [Objects](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1421) · [Initialization](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L390) · [Object constraints](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L294) |
| 6.5 | Generics, ports and parameters | Tested | [Formal conversions](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L72) · [Input conversions](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L110) · [Interfaces](../LeanVHDL/ResolvedCore/Index.lean#L727) · [Associations](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L239) · [Generic subtype](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L497) · [Variable parameters](../LeanVHDL/Simulation/Subprogram.lean#L85) |
| 6.6 | Aliases | Tested | [Alias resolution](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L636) · [Object views](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L611) |
| 6.7 | User-defined attributes | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/Specifications.lean#L38) · [Attribute types](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2763) |
| 6.8 | Component declarations | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/Interfaces.lean#L134) · [Interface scope](../LeanVHDL/ResolvedCore/Index.lean#L1045) |
| 6.9 | Group templates | Tested | [Template parser](../LeanVHDL/VHDLFrontEnd/Parser/Specifications.lean#L58) · [Class checks](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2810) |
| 6.10 | Group membership | Tested | [Member lookup](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2790) · [Validation](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2810) |
| 6.11 | PSL clock declarations | Out of scope | — |

## 7. Specifications

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 7.1 | Specification targets | Tested | [Source model](../LeanVHDL/ResolvedCore/Units.lean#L120) · [Indexing](../LeanVHDL/ResolvedCore/Index.lean#L1079) |
| 7.2 | Attribute specifications | Tested | [Targets](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2720) · [Validation](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2833) |
| 7.3 | Configuration specifications | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/Specifications.lean#L117) · [Binding rules](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L597) · [Selection](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L564) |
| 7.4 | Disconnection specifications | Tested | [Analysis](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Disconnection.lean#L103) · [Delays](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Disconnection.lean#L130) |

## 8. Names

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 8.1 | Name resolution | Tested | [Lookup](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L416) |
| 8.2 | Simple names | Tested | [Visibility](../LeanVHDL/ResolvedCore/Names.lean#L313) · [Resolution](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1840) |
| 8.3 | Selected names and record fields | Tested | [Members](../LeanVHDL/ResolvedCore/Names.lean#L383) · [Fields](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1727) |
| 8.4 | Indexed names | Tested | [Index checks](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2200) · [Element selection](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Selections.lean#L55) |
| 8.5 | Array slices | Tested | [Slice checks](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2200) · [Slice selection](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Selections.lean#L67) |
| 8.6 | Attribute names | Tested | [Prefix lookup](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1054) · [Attribute selection](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2619) |
| 8.7 | External names | Tested | [Path analysis](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1681) · [Hierarchy lookup](../LeanVHDL/ResolvedCore/Semantic/Concurrent/External.lean#L122) |

## 9. Expressions

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 9.1 | Expression types and evaluation | Tested | [Analysis](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1698) · [Execution](../LeanVHDL/Simulation/Process.lean#L732) |
| 9.2 | Operators and overloads | Tested | [Overload resolution](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1905) · [Universal operands](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1883) · [Predefined operators](../LeanVHDL/Standard/Operations.lean#L223) |
| 9.3 | Operands, calls, literals and aggregates | Tested | [Literals](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1791) · [Calls and indexing](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2149) · [Aggregates](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2273) · [Aggregate bounds](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean#L1379) |
| 9.4 | Locally and globally static expressions | Tested | [Classification](../LeanVHDL/ResolvedCore/Semantic/Model.lean#L26) · [Evaluation](../LeanVHDL/ResolvedCore/Semantic/Eval.lean#L162) |
| 9.5 | Universal integer and real expressions | Tested | [Type context](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L205) · [Numeric literals](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1791) |

## 10. Sequential statements

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 10.1 | Statement sequences | Tested | [Analysis](../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L142) · [Compilation](../LeanVHDL/Simulation/Process.lean#L217) |
| 10.2 | WAIT and resumption | Tested | [Wake sources](../LeanVHDL/Simulation/Scheduler.lean#L50) · [Suspension](../LeanVHDL/Simulation/Process.lean#L139) · [Resumption](../LeanVHDL/Simulation/Scheduler.lean#L56) |
| 10.3 | ASSERT | Tested | [Analysis](../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L222) · [Execution](../LeanVHDL/Simulation/Process.lean#L235) |
| 10.4 | REPORT | Tested | [Analysis](../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L228) · [Execution](../LeanVHDL/Simulation/Process.lean#L238) |
| 10.5 | Signal assignments, SELECT?, FORCE and RELEASE | Tested | [Selection](../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L270) · [Waveforms](../LeanVHDL/Simulation/Projection.lean#L27) · [Force and release](../LeanVHDL/Simulation/Force.lean#L75) |
| 10.6 | Variable assignments and SELECT? | Tested | [Selection](../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L270) · [Immediate update](../LeanVHDL/Simulation/Process.lean#L123) |
| 10.7 | Procedure calls | Tested | [Call](../LeanVHDL/Simulation/Process.lean#L186) · [Parameters](../LeanVHDL/Simulation/Subprogram.lean#L134) |
| 10.8 | IF, ELSIF and ELSE | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/Statements.lean#L125) · [Branching](../LeanVHDL/Simulation/Process.lean#L243) |
| 10.9 | CASE and CASE? | Tested | [Matching choices](../LeanVHDL/ResolvedCore/Semantic/Behavior/Matching.lean#L103) · [Branch selection](../LeanVHDL/Simulation/Process.lean#L197) |
| 10.10 | LOOP, FOR and WHILE | Tested | [Loop execution](../LeanVHDL/Simulation/Process.lean#L177) |
| 10.11 | NEXT | Tested | [Loop target](../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L88) · [Next iteration](../LeanVHDL/Simulation/Process.lean#L254) |
| 10.12 | EXIT | Tested | [Loop target](../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L88) · [Leave loop](../LeanVHDL/Simulation/Process.lean#L256) |
| 10.13 | RETURN | Tested | [Procedure return](../LeanVHDL/Simulation/Execute.lean#L185) · [Function result](../LeanVHDL/Simulation/Execute.lean#L190) · [Result constraints](../LeanVHDL/Simulation/Process.lean#L590) |
| 10.14 | NULL | Tested | [No operation](../LeanVHDL/Simulation/Process.lean#L226) |

## 11. Concurrent statements

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 11.1 | Concurrent statement analysis | Tested | [Analysis](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L533) |
| 11.2 | Blocks and guards | Tested | [Block analysis](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L425) · [Guards](../LeanVHDL/Simulation/Process.lean#L797) |
| 11.3 | Processes and sensitivity lists | Tested | [Processes](../LeanVHDL/Simulation/Process.lean#L758) · [PROCESS(ALL)](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Sensitivity.lean#L111) |
| 11.4 | Concurrent procedure calls | Tested | [Call resolution](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L517) · [Sensitivity](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Sensitivity.lean#L128) |
| 11.5 | Concurrent assertions | Tested | [Equivalent process](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L491) · [Passivity](../LeanVHDL/ResolvedCore/Semantic/Behavior/Validate.lean#L453) |
| 11.6 | Concurrent signal assignments and SELECT? | Tested | [Waveforms](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L420) · [Equivalent process](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L491) |
| 11.7 | Component, entity and configuration instances | Tested | [Instantiation](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L315) · [Default binding](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L484) · [Elaboration](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L643) |
| 11.8 | FOR, IF and CASE generate statements | Tested | [FOR](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L443) · [IF](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L455) · [CASE](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L469) · [Elaboration](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L675) |

## 12. Scope and visibility

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 12.1 | Declarative regions | Tested | [Scope creation](../LeanVHDL/ResolvedCore/Names.lean#L200) · [Region indexing](../LeanVHDL/ResolvedCore/Index.lean#L817) |
| 12.2 | Scope of a declaration | Tested | [Declarations](../LeanVHDL/ResolvedCore/Names.lean#L220) · [Declaration order](../LeanVHDL/ResolvedCore/Names.lean#L171) |
| 12.3 | Visibility and hiding | Tested | [Hiding](../LeanVHDL/ResolvedCore/Names.lean#L301) · [Lookup](../LeanVHDL/ResolvedCore/Names.lean#L313) · [Initializer scope](../LeanVHDL/ResolvedCore/Index.lean#L1038) |
| 12.4 | USE clauses | Tested | [Imports](../LeanVHDL/ResolvedCore/Index.lean#L765) · [Visibility](../LeanVHDL/ResolvedCore/Names.lean#L273) |
| 12.5 | Context for overload resolution | Tested | [Candidates](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2067) · [Expected type](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L205) |

## 13. Design units and libraries

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 13.1 | Primary and secondary units | Tested | [Required unit](../LeanVHDL/VHDLFrontEnd/Parser/DesignUnits.lean#L89) · [Unit kinds](../LeanVHDL/ResolvedCore/Units.lean#L26) · [Indexing](../LeanVHDL/ResolvedCore/Index.lean#L440) |
| 13.2 | Design libraries and logical names | Tested | [Libraries](../LeanVHDL/ResolvedCore/Index.lean#L191) · [Logical names](../LeanVHDL/ResolvedCore/Index.lean#L183) |
| 13.3 | Context declarations | Tested | [Parser](../LeanVHDL/VHDLFrontEnd/Parser/DesignUnits.lean#L54) · [Indexing](../LeanVHDL/ResolvedCore/Index.lean#L440) |
| 13.4 | Context clauses and references | Tested | [Name resolution](../LeanVHDL/ResolvedCore/Index.lean#L765) |
| 13.5 | Analysis order and replacement of units | Tested | [Replacement](../LeanVHDL/ResolvedCore/Index.lean#L267) · [Ordering](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L790) |

## 14. Elaboration and simulation

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 14.1 | From analyzed units to a running design | Tested | [Elaboration](../LeanVHDL/ResolvedCore/Semantic/Concurrent/API.lean#L33) · [Simulation](../LeanVHDL/Simulation.lean#L59) |
| 14.2 | Design hierarchy | Tested | [Root selection](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L772) · [Instances](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L620) |
| 14.3 | Block, package and subprogram headers | Tested | [Interfaces](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L262) · [Package maps](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L317) · [Parameters](../LeanVHDL/Simulation/Subprogram.lean#L134) |
| 14.4 | Declaration initialization and side effects | Tested | [Declaration order](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L420) · [Bounds](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean#L1686) · [Initializers](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean#L1665) · [Stopping](../LeanVHDL/Simulation.lean#L80) |
| 14.5 | Statement elaboration | Tested | [Region expansion](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L712) · [Drivers](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Drivers.lean#L96) |
| 14.6 | Dynamic elaboration and call frames | Tested | [Local objects](../LeanVHDL/Simulation/Objects.lean#L107) · [Call frames](../LeanVHDL/Simulation/Subprogram.lean#L169) |
| 14.7 | Initialization, delta cycles and timed execution | Tested | [Initialization](../LeanVHDL/Simulation/Scheduler.lean#L221) · [Simulation cycle](../LeanVHDL/Simulation/Scheduler.lean#L252) · [Signal updates](../LeanVHDL/Simulation/Network.lean#L350) · [Composite sources](../LeanVHDL/Simulation/PortConversions.lean#L59) |

## 15. Lexical elements

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 15.1 | Source text and tokens | Tested | [Lexer](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L366) · [Token model](../LeanVHDL/VHDLFrontEnd/CST.lean#L43) |
| 15.2 | Character repertoire | Tested | [Letters](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L67) · [Graphic characters](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L72) |
| 15.3 | Tokens, separators and delimiters | Tested | [Tokens](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L294) · [Separators](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L238) |
| 15.4 | Basic and extended identifiers | Tested | [Escaping](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L151) · [Case folding](../LeanVHDL/VHDLFrontEnd/CST.lean#L125) |
| 15.5 | Decimal and based numbers | Tested | [Scanner](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L267) · [Literal values](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1791) |
| 15.6 | Character literals | Tested | [Character recognition](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L302) · [Literal values](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1791) |
| 15.7 | String literals | Tested | [Quoted text](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L151) · [Element types](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L1809) |
| 15.8 | Bit strings, extension and truncation | Tested | [Decoding](../LeanVHDL/ResolvedCore/Semantic/BitString.lean#L71) · [Width checks](../LeanVHDL/ResolvedCore/Semantic/BitString.lean#L57) |
| 15.9 | Line and block comments | Tested | [Comments](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L238) |
| 15.10 | Reserved words | Tested | [Keyword list](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L54) |
| 15.11 | Tool directives | Tested | [Identifiers](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L221) · [Source positions](../LeanVHDL/VHDLFrontEnd/Lexer.lean#L371) |

## 16. Predefined environment and standard packages

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 16.1 | Predefined declarations and package sources | Tested | [Embedded sources](../LeanVHDL/Standard/Sources.lean#L42) · [Initial environment](../LeanVHDL/Standard/Bootstrap.lean#L61) |
| 16.2 | Predefined attributes | Tested | [Scalar](../LeanVHDL/ResolvedCore/Semantic/Eval.lean#L72) · [Bounds](../LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2535) · [Signals](../LeanVHDL/Simulation/History.lean#L50) · [Delayed signals](../LeanVHDL/Simulation/Implicit.lean#L42) · [Names](../LeanVHDL/ResolvedCore/Semantic/Concurrent/NameAttributes.lean#L109) |
| 16.3 | STD.STANDARD | Tested | [Declarations](../LeanVHDL/Standard/VHDL2008/STD/Standard.lean#L24) · [Initialization](../LeanVHDL/Standard/Bootstrap.lean#L61) |
| 16.4 | STD.TEXTIO | Tested | [Declarations](../LeanVHDL/Standard/VHDL2008/STD/TextIO.lean#L23) · [Procedures](../LeanVHDL/Simulation/TextIO/Compile.lean#L90) · [Line transfers](../LeanVHDL/ResolvedCore/Semantic/FileStore.lean#L149) |
| 16.5 | STD.ENV | Tested | [Resolution](../LeanVHDL/Standard/Operations.lean#L226) · [Built-in interface](../LeanVHDL/Standard/Declarations.lean#L27) · [Declarations](../LeanVHDL/Standard/VHDL2008/STD/Env.lean#L23) · [STOP and FINISH](../LeanVHDL/Standard/Operations.lean#L311) |
| 16.6 | MATH_REAL and MATH_COMPLEX | Tested | [Real functions](../LeanVHDL/Standard/MathReal.lean#L175) · [Complex functions](../LeanVHDL/Standard/VHDL2008/IEEE/MathComplex.lean#L1110) |
| 16.7 | STD_LOGIC_1164 | Tested | [Resolution](../LeanVHDL/Standard/StdLogic1164.lean#L105) · [Logic operations](../LeanVHDL/Standard/LogicOperations.lean#L186) |
| 16.8 | NUMERIC_STD, NUMERIC_BIT and unsigned packages | Tested | [STD](../LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L24) · [BIT](../LeanVHDL/Standard/VHDL2008/IEEE/NumericBit.lean#L24) · [STD_UNSIGNED](../LeanVHDL/Standard/VHDL2008/IEEE/NumericStdUnsigned.lean#L23) · [BIT_UNSIGNED](../LeanVHDL/Standard/VHDL2008/IEEE/NumericBitUnsigned.lean#L23) · [Arithmetic](../LeanVHDL/Standard/NumericStd.lean#L370) |
| 16.9 | IEEE standard and bit contexts | Tested | [IEEE_STD_CONTEXT](../LeanVHDL/Standard/VHDL2008/IEEE/StdContext.lean#L23) · [IEEE_BIT_CONTEXT](../LeanVHDL/Standard/VHDL2008/IEEE/BitContext.lean#L23) |
| 16.10 | Fixed-point types and arithmetic | Tested | [Generic package](../LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L23) · [FIXED_PKG](../LeanVHDL/Standard/VHDL2008/IEEE/FixedPkg.lean#L23) · [Operations](../LeanVHDL/Standard/Fixed/Operations.lean#L55) |
| 16.11 | Floating-point types and arithmetic | Tested | [Generic package](../LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L23) · [FLOAT_PKG](../LeanVHDL/Standard/VHDL2008/IEEE/FloatPkg.lean#L23) · [Operations](../LeanVHDL/Standard/Floating/Operations.lean#L105) |

## 17. VHPI interface

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 17.1 | Interface overview | Out of scope | — |
| 17.2 | Interface organization | Out of scope | — |
| 17.3 | Capabilities | Out of scope | — |
| 17.4 | Object handles | Out of scope | — |

## 18. VHPI lookup

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 18.1 | Access to model data | Out of scope | — |
| 18.2 | Object relationships | Out of scope | — |
| 18.3 | Property queries | Out of scope | — |
| 18.4 | Lookup by name | Out of scope | — |

## 19. VHPI object model

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 19.1 | Model overview | Out of scope | — |
| 19.2 | Notation | Out of scope | — |
| 19.3 | Class hierarchy | Out of scope | — |
| 19.4 | Names and properties | Out of scope | — |
| 19.5 | Uninstantiated units (`stdUninstantiated`) | Out of scope | — |
| 19.6 | Instance hierarchy (`stdHierarchy`) | Out of scope | — |
| 19.7 | Types (`stdTypes`) | Out of scope | — |
| 19.8 | Expressions (`stdExpr`) | Out of scope | — |
| 19.9 | Specifications (`stdSpec`) | Out of scope | — |
| 19.10 | Subprograms (`stdSubprograms`) | Out of scope | — |
| 19.11 | Statements (`stdStmts`) | Out of scope | — |
| 19.12 | Connections (`stdConnectivity`) | Out of scope | — |
| 19.13 | Callbacks (`stdCallbacks`) | Out of scope | — |
| 19.14 | Simulation engine (`stdEngine`) | Out of scope | — |
| 19.15 | Foreign code (`stdForeign`) | Out of scope | — |
| 19.16 | Metadata (`stdMeta`) | Out of scope | — |
| 19.17 | Tool properties (`stdTool`) | Out of scope | — |
| 19.18 | Application contexts | Out of scope | — |

## 20. VHPI execution phases

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 20.1 | Tool lifecycle | Out of scope | — |
| 20.2 | Registration | Out of scope | — |
| 20.3 | Analysis | Out of scope | — |
| 20.4 | Elaboration | Out of scope | — |
| 20.5 | Initialization | Out of scope | — |
| 20.6 | Simulation | Out of scope | — |
| 20.7 | Save | Out of scope | — |
| 20.8 | Restart | Out of scope | — |
| 20.9 | Reset | Out of scope | — |
| 20.10 | Termination | Out of scope | — |

## 21. VHPI callbacks

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 21.1 | Callback model | Out of scope | — |
| 21.2 | Callback functions | Out of scope | — |
| 21.3 | Trigger conditions | Out of scope | — |

## 22. VHPI values and transactions

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 22.1 | Value access | Out of scope | — |
| 22.2 | Value representation | Out of scope | — |
| 22.3 | Reading values | Out of scope | — |
| 22.4 | Formatting values | Out of scope | — |
| 22.5 | Writing values | Out of scope | — |
| 22.6 | Driver transactions | Out of scope | — |

## 23. VHPI functions

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 23.1 | Function conventions | Out of scope | — |
| 23.2 | `vhpi_assert` | Out of scope | — |
| 23.3 | `vhpi_check_error` | Out of scope | — |
| 23.4 | `vhpi_compare_handles` | Out of scope | — |
| 23.5 | `vhpi_control` | Out of scope | — |
| 23.6 | `vhpi_create` | Out of scope | — |
| 23.7 | `vhpi_disable_cb` | Out of scope | — |
| 23.8 | `vhpi_enable_cb` | Out of scope | — |
| 23.9 | `vhpi_format_value` | Out of scope | — |
| 23.10 | `vhpi_get` | Out of scope | — |
| 23.11 | `vhpi_get_cb_info` | Out of scope | — |
| 23.12 | `vhpi_get_data` | Out of scope | — |
| 23.13 | `vhpi_get_foreignf_info` | Out of scope | — |
| 23.14 | `vhpi_get_next_time` | Out of scope | — |
| 23.15 | `vhpi_get_phys` | Out of scope | — |
| 23.16 | `vhpi_get_real` | Out of scope | — |
| 23.17 | `vhpi_get_str` | Out of scope | — |
| 23.18 | `vhpi_get_time` | Out of scope | — |
| 23.19 | `vhpi_get_value` | Out of scope | — |
| 23.20 | `vhpi_handle` | Out of scope | — |
| 23.21 | `vhpi_handle_by_index` | Out of scope | — |
| 23.22 | `vhpi_handle_by_name` | Out of scope | — |
| 23.23 | `vhpi_is_printable` | Out of scope | — |
| 23.24 | `vhpi_iterator` | Out of scope | — |
| 23.25 | `vhpi_printf` | Out of scope | — |
| 23.26 | `vhpi_protected_call` | Out of scope | — |
| 23.27 | `vhpi_put_data` | Out of scope | — |
| 23.28 | `vhpi_put_value` | Out of scope | — |
| 23.29 | `vhpi_register_cb` | Out of scope | — |
| 23.30 | `vhpi_register_foreignf` | Out of scope | — |
| 23.31 | `vhpi_release_handle` | Out of scope | — |
| 23.32 | `vhpi_remove_cb` | Out of scope | — |
| 23.33 | `vhpi_scan` | Out of scope | — |
| 23.34 | `vhpi_schedule_transaction` | Out of scope | — |
| 23.35 | `vhpi_vprintf` | Out of scope | — |

## 24. Standard tool directives

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| 24.1 | PROTECT envelopes | Tested | [Author input](../LeanVHDL/VHDLFrontEnd/Protect/Author.lean#L93) · [Transport](../LeanVHDL/VHDLFrontEnd/Protect/Encoding.lean#L101) · [Recipient input](../LeanVHDL/VHDLFrontEnd/Protect/Envelope.lean#L175) · [Authorized simulation](../LeanVHDL/Simulation/Protected.lean#L155) · [Viewports](../LeanVHDL/Simulation/Viewport.lean#L76) · [Object lookup](../LeanVHDL/Simulation/Viewport/Rules.lean#L78) · [Access modes](../LeanVHDL/Simulation/Viewport/Access.lean#L26) · [OpenSSL host](../tools/protect/OpenSSL.lean#L152) |

## Annexes

| Clause | Topic | Status | LeanVHDL code |
| --- | --- | --- | --- |
| Annex A | Files distributed with the standard | Reference | — |
| Annex B | VHPI C header | Out of scope | — |
| Annex C | VHDL grammar | Reference | — |
| Annex D | Portability | Reference | — |
| Annex E | Changes since VHDL-2002 | Reference | — |
| Annex F | Features considered for removal | Reference | — |
| Annex G | Standard package usage | Reference | — |
| Annex H | Protection directive usage | Reference | — |
| Annex I | Terminology | Reference | — |
| Annex J | Bibliography | Reference | — |
