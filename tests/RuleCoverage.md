<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL-2008 rules exercised by the tests

[Clause inventory](VHDL2008Conformance.md) · [Audit findings](ConformanceAudit.md) · [Run the suites](README.md#rerun-the-tests)

Use the [inventory](VHDL2008Conformance.md) to find implementation code.
The tables below link each in-scope topic to examples that exercise specific
rules. Each row says what to look for in the linked fixture or check. Several
rows can refer to the same test. Counting rows gives neither a test total nor
a conformance percentage. See the [audit findings](ConformanceAudit.md#port-conversions-package-bodies-and-time-resolution) for recent fixes.

`lake test` runs the native checks, including tests inside imported modules.
The last two rows use the separate [OpenSSL tests](../tools/protect/test.sh).
The [limits of these checks](ConformanceAudit.md#limits) matter especially
for nested declarations, protected input and external data.

## 3. Entities, architectures and configurations

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 3.1 | Index the embedded units in dependency order even with reversed input. | [`Index.checkCatalog`](../LeanVHDLTest/Standard/Index.lean#L175) |
| 3.2 | Bind a formal type before checking a port assignment. | [`Generics.genericentityCase`](../LeanVHDLTest/Simulation/Generics.lean#L225) |
| 3.2 | An entity can call a passive procedure with a signal input. | [`LanguageCalls.passiveCall`](../LeanVHDLTest/Simulation/LanguageCalls.lean#L172) |
| 3.3 | Choose the default architecture and expand its blocks. | [`Concurrent.blocksAndArchitecture`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L129) |
| 3.4 | Allow declarations before the outer configuration block. | [`Declarations.configurationItems`](../LeanVHDLTest/Simulation/Declarations.lean#L164) |
| 3.4 | Select the requested configuration and resolve the component bindings. | [`Concurrent.configurations`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L211) |

## 4. Subprograms and packages

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 4.1 | Resolve calls through aliases to their original bodies. | [`Concurrent.aliasBodies`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L107) |
| 4.2 | Match a declaration's expanded default even after its simple name is hidden. | [`LanguageCalls.expandedDefault`](../LeanVHDLTest/Simulation/LanguageCalls.lean#L19) |
| 4.3 | Preserve the bounds of an open record field across nested returns. | [`Declarations.openRecordResult`](../LeanVHDLTest/Simulation/Declarations.lean#L416) |
| 4.3 | Keep separate parameter values in recursive calls. | [`Generics.recCase`](../LeanVHDLTest/Simulation/Generics.lean#L101) |
| 4.3 | Copy results back through procedure frames suspended by a wait. | [`Generics.procedureCase`](../LeanVHDLTest/Simulation/Generics.lean#L200) |
| 4.3 | A suspended procedure retains the bounds of an array of words until copy-back. | [`CompositeBounds.procedures`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L108) |
| 4.4 | Specialize a function and a procedure independently. | [`Generics.subCase`](../LeanVHDLTest/Simulation/Generics.lean#L80) · [`Generics.subprocCase`](../LeanVHDLTest/Simulation/Generics.lean#L364) |
| 4.5 | Select between overloaded generic declarations by their original profiles. | [`Subprograms.pickCase`](../LeanVHDLTest/Simulation/Subprograms.lean#L21) |
| 4.5 | Reject an operator actual with the wrong profile. | [`Generics.wrongprofileCase`](../LeanVHDLTest/Simulation/Generics.lean#L386) |
| 4.6 | Resolve multiple scalar leaves during initialization and again after updates. | [`Language.resolution`](../LeanVHDLTest/Simulation/Language.lean#L328) |
| 4.6 | Resolve a whole composite and reject a partial override of a single member. | [`Force.checkWhole`](../LeanVHDLTest/Simulation/Force.lean#L377) · [`Force.checkMember`](../LeanVHDLTest/Simulation/Force.lean#L369) |
| 4.7 | Make a package's public declarations visible in a consumer. | [`Index.checkConsumer`](../LeanVHDLTest/Standard/Index.lean#L80) |
| 4.7 | Keep a function body in the package body and reject it in the package declaration. | [`Parser.designGrammar`](../LeanVHDLTest/Frontend/Parser.lean#L92) |
| 4.8 | Resolve a nested package body in each specialization and exclude later and private declarations from invalid uses. | [`Declarations.nestedPackageBody`](../LeanVHDLTest/Simulation/Declarations.lean#L270) · [`Language.packageVisibility`](../LeanVHDLTest/Simulation/Language.lean#L722) |
| 4.8 | Complete a deferred constant in a nested body. | [`Generics.deferredCase`](../LeanVHDLTest/Simulation/Generics.lean#L294) |
| 4.9 | Preserve private names and instance-specific bounds when specializing an inner generic package. | [`Declarations.nestedTemplate`](../LeanVHDLTest/Simulation/Declarations.lean#L310) · [`Declarations.localTemplate`](../LeanVHDLTest/Simulation/Declarations.lean#L349) |
| 4.9 | Retain separate constants in two instances of one package. | [`Generics.pkgCase`](../LeanVHDLTest/Simulation/Generics.lean#L22) |
| 4.9 | Reject a formal package actual from the wrong template. | [`Generics.mismatchpkgCase`](../LeanVHDLTest/Simulation/Generics.lean#L414) |
| 4.10 | Check the default expression and the declared result mark independently of the overload profile. | [`Semantic.defaultConformance`](../LeanVHDLTest/ResolvedCore/Semantic.lean#L291) · [`LanguageCalls.changedResult`](../LeanVHDLTest/Simulation/LanguageCalls.lean#L48) |

## 5. Types

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 5.1 | Distinguish nominal types during overload selection. | [`Semantic.userTypes`](../LeanVHDLTest/ResolvedCore/Semantic.lean#L101) |
| 5.2 | Preserve enumeration spelling and the primary unit of a physical type. | [`ScalarText.scalarText`](../LeanVHDLTest/Simulation/ScalarText.lean#L21) |
| 5.2 | Check numeric conversions, ranges and arithmetic on static values. | [`Semantic.numericAndConstraints`](../LeanVHDLTest/ResolvedCore/Semantic.lean#L190) |
| 5.2 | Reject a scalar result outside the declared subtype even with a wider destination. | [`Language.checkScalarRanges`](../LeanVHDLTest/Simulation/Language.lean#L507) |
| 5.2 | Resolve predefined extrema for scalar types and distinguish a local overload. | [`Extrema.scalars`](../LeanVHDLTest/Standard/Extrema.lean#L23) · [`Extrema.named`](../LeanVHDLTest/Standard/Extrema.lean#L36) · [`Extrema.shadow`](../LeanVHDLTest/Standard/Extrema.lean#L49) |
| 5.3 | Reduce scalar elements, check null identities and preserve the selected operand’s range. | [`Extrema.reductions`](../LeanVHDLTest/Standard/Extrema.lean#L61) · [`Extrema.empty`](../LeanVHDLTest/Standard/Extrema.lean#L81) · [`Extrema.bounds`](../LeanVHDLTest/Standard/Extrema.lean#L93) · [`Extrema.slice`](../LeanVHDLTest/Standard/Extrema.lean#L119) · [`Extrema.nullScalars`](../LeanVHDLTest/Standard/Extrema.lean#L125) |
| 5.3 | Check each dimension, including equal element counts with different shapes. | [`Arrays.cases`](../LeanVHDLTest/Simulation/Arrays.lean#L81) · [`Arrays.shapeMismatchDecls`](../LeanVHDLTest/Simulation/Arrays.lean#L69) |
| 5.3 | Constrain an array element or record field separately for each object. | [`Declarations.compositeConstraints`](../LeanVHDLTest/Simulation/Declarations.lean#L216) |
| 5.3 | Infer open port ranges from converter profiles and type marks. Reject contradictory or missing ranges. | [`PortBounds.markBounds`](../LeanVHDLTest/Simulation/PortBounds.lean#L62) · [`PortBounds.inoutBounds`](../LeanVHDLTest/Simulation/PortBounds.lean#L95) · [`PortBounds.conflictingBounds`](../LeanVHDLTest/Simulation/PortBounds.lean#L374) · [`PortBounds.missingParameterBounds`](../LeanVHDLTest/Simulation/PortBounds.lean#L369) |
| 5.3 | Infer the common word range of an array or matrix and reject a ragged initializer. | [`CompositeBounds.aggregates`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L42) |
| 5.4 | Differentiate assignment of an existing address from a fresh allocation. | [`Storage.aliases`](../LeanVHDLTest/Simulation/Storage.lean#L22) |
| 5.4 | Reject use of an alias after deallocation and reuse of its variable. | [`Language.invalidHeapReads`](../LeanVHDLTest/Simulation/Language.lean#L517) |
| 5.5 | Require a type mark after FILE OF. A separately constrained named subtype is legal. | [`Parser.designGrammar`](../LeanVHDLTest/Frontend/Parser.lean#L92) |
| 5.5 | Share the file cursor through a parameter and preserve it on a failed reopen. | [`Storage.numbers`](../LeanVHDLTest/Simulation/Storage.lean#L64) |
| 5.5 | Report the record length and preserve untouched elements in a short read. | [`Storage.strings`](../LeanVHDLTest/Simulation/Storage.lean#L95) · [`Storage.shortRead`](../LeanVHDLTest/Simulation/Storage.lean#L254) |
| 5.6 | Keep private fields separate across receivers and across calls. | [`Storage.counters`](../LeanVHDLTest/Simulation/Storage.lean#L133) · [`Storage.localCounter`](../LeanVHDLTest/Simulation/Storage.lean#L183) |
| 5.6 | Reject private helper access, an exposed access value and a wait inside a method. | [`Storage.hidden`](../LeanVHDLTest/Simulation/Storage.lean#L199) · [`Storage.publicAccess`](../LeanVHDLTest/Simulation/Storage.lean#L205) · [`Storage.sleeping`](../LeanVHDLTest/Simulation/Storage.lean#L220) |
| 5.7 | Check string conversion for characters, enumeration values and physical units. | [`ScalarText.scalarText`](../LeanVHDLTest/Simulation/ScalarText.lean#L21) |
| 5.7 | Exercise real formatting and the textual output of a WRITE call. | [`ScalarText.realText`](../LeanVHDLTest/Simulation/ScalarText.lean#L114) · [`ScalarText.writeFormat`](../LeanVHDLTest/Simulation/ScalarText.lean#L159) |

## 6. Declarations

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 6.1 | Resolve a use at the declaration point, including hiding by a local declaration. | [`Names.scopeTests`](../LeanVHDLTest/ResolvedCore/Names.lean#L40) |
| 6.2 | Preserve incomplete type identity through recursive record completion. | [`Storage.nodes`](../LeanVHDLTest/Simulation/Storage.lean#L38) |
| 6.3 | Preserve an actual array's bounds and direction in an open interface. | [`ArrayAssociations.openPortRange`](../LeanVHDLTest/Simulation/ArrayAssociations.lean#L106) |
| 6.3 | Apply bounds to designated arrays, including null access values. | [`Storage.constrained`](../LeanVHDLTest/Simulation/Storage.lean#L175) |
| 6.4 | Elaborate an inline constraint for each identifier, and a named constraint once. | [`Language.boundEffects`](../LeanVHDLTest/Simulation/Language.lean#L592) |
| 6.4 | Give each call a new local file and close it on early return. | [`Storage.localFile`](../LeanVHDLTest/Simulation/Storage.lean#L234) |
| 6.4 | Reject an ordinary shared scalar under the 2008 rules. | [`Storage.sharedScalar`](../LeanVHDLTest/Simulation/Storage.lean#L147) |
| 6.4 | Reject signals and variables with an open field or element during analysis. | [`CompositeBounds.invalid`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L210) |
| 6.5 | Use earlier actuals for omitted generic defaults and reject duplicate associations. | [`Generics.defaultsCase`](../LeanVHDLTest/Simulation/Generics.lean#L317) · [`Generics.repeatCase`](../LeanVHDLTest/Simulation/Generics.lean#L475) |
| 6.5 | Keep the caller’s bounds and index direction for every instance of a generic type. | [`GenericTypes.vectorBounds`](../LeanVHDLTest/Simulation/GenericTypes.lean#L30) · [`GenericTypes.matrixBounds`](../LeanVHDLTest/Simulation/GenericTypes.lean#L41) · [`GenericTypes.capturedItem`](../LeanVHDLTest/Simulation/GenericTypes.lean#L49) |
| 6.5 | Preserve a field constraint and the low and high bounds of a scalar passed by name or by position. | [`GenericTypes.fieldConstraint`](../LeanVHDLTest/Simulation/GenericTypes.lean#L66) · [`GenericTypes.namedRange`](../LeanVHDLTest/Simulation/GenericTypes.lean#L87) · [`GenericTypes.positionalRange`](../LeanVHDLTest/Simulation/GenericTypes.lean#L94) |
| 6.5 | Reject values passed to a type formal and subtypes passed to a constant formal. | [`GenericTypes.literalAsType`](../LeanVHDLTest/Simulation/GenericTypes.lean#L116) · [`GenericTypes.typeAsValue`](../LeanVHDLTest/Simulation/GenericTypes.lean#L123) |
| 6.5 | Convert a whole formal in both directions and retain empty actual selections. | [`PortConversions.convertedInout`](../LeanVHDLTest/Simulation/PortConversions.lean#L55) · [`PortConversions.nullSlice`](../LeanVHDLTest/Simulation/PortConversions.lean#L124) |
| 6.5 | Convert a formal element or record slice while checking bounds and full coverage. | [`PortConversions.selectedOutputs`](../LeanVHDLTest/Simulation/PortConversions.lean#L162) · [`PortConversions.selectedSlices`](../LeanVHDLTest/Simulation/PortConversions.lean#L203) · [`Language.invalidPortMaps`](../LeanVHDLTest/Simulation/Language.lean#L690) |
| 6.5 | Check LINKAGE bounds without invoking a converter. Reject an unconnected open output even with a default. | [`PortBounds.linkageBounds`](../LeanVHDLTest/Simulation/PortBounds.lean#L188) · [`PortBounds.unconnectedOutput`](../LeanVHDLTest/Simulation/PortBounds.lean#L379) · [`Language.invalidConversionDesigns`](../LeanVHDLTest/Simulation/Language.lean#L677) |
| 6.5 | Read and drive the same selected element across both conversion directions. | [`PortConversions.selectedInout`](../LeanVHDLTest/Simulation/PortConversions.lean#L317) |
| 6.5 | Resolve a caller constant in an index and reject a generic selector. | [`PortConversions.shadowedPortIndex`](../LeanVHDLTest/Simulation/PortConversions.lean#L366) · [`PortConversions.nonstaticPortIndex`](../LeanVHDLTest/Simulation/PortConversions.lean#L370) |
| 6.5 | Allow a same-type direct path in either direction of an INOUT conversion. | [`PortBounds.outwardOnly`](../LeanVHDLTest/Simulation/PortBounds.lean#L139) · [`PortBounds.inwardOnly`](../LeanVHDLTest/Simulation/PortBounds.lean#L182) |
| 6.5 | Capture the destination index at procedure entry. | [`Initialization.initializerCall`](../LeanVHDLTest/Simulation/Initialization.lean#L102) |
| 6.5 | Evaluate the index of a directly associated `inout` variable once, even when the index function changes state. | [`CompositeBounds.procedures`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L108) |
| 6.5 | Read and write the same element across an inward conversion, a wait and an outward conversion. | [`CompositeBounds.convertedParameter`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L186) |
| 6.5 | Select a field of an open record signal through the actual signal’s driver and index range. | [`CompositeBounds.signalParameter`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L172) |
| 6.6 | Select an overloaded converter by alias signature for both OUT and BUFFER. | [`PortBounds.outputBounds`](../LeanVHDLTest/Simulation/PortBounds.lean#L18) · [`PortBounds.bufferBounds`](../LeanVHDLTest/Simulation/PortBounds.lean#L59) |
| 6.6 | Resolve value, function and operator aliases by the declarations they denote. | [`Semantic.aliases`](../LeanVHDLTest/ResolvedCore/Semantic.lean#L356) |
| 6.6 | Reject illegal alias designators and mismatched signatures. | [`Semantic.invalidAliases`](../LeanVHDLTest/ResolvedCore/Semantic.lean#L399) |
| 6.7 | Keep a stored attribute value after its source signal changes. | [`Language.attributes`](../LeanVHDLTest/Simulation/Language.lean#L251) |
| 6.8 | Bind a component through an explicit configuration. | [`Concurrent.configurations`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L211) |
| 6.9 | Permit an empty final class in a boxed group template. | [`Declarations.emptyTail`](../LeanVHDLTest/Simulation/Declarations.lean#L45) |
| 6.10 | Use a group as a constituent and reject an illegal membership. | [`Declarations.groups`](../LeanVHDLTest/Simulation/Declarations.lean#L23) · [`Language.declarations`](../LeanVHDLTest/Simulation/Language.lean#L478) |

## 7. Specifications

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 7.1 | Bind specifications to declarations before elaborating their users. | [`Declarations.configurationItems`](../LeanVHDLTest/Simulation/Declarations.lean#L164) |
| 7.2 | Apply an attribute to a group and read the value through the group name. | [`Declarations.groups`](../LeanVHDLTest/Simulation/Declarations.lean#L23) |
| 7.3 | Accept an explicit closing END FOR before the architecture body. | [`Declarations.explicitEnd`](../LeanVHDLTest/Simulation/Declarations.lean#L191) |
| 7.3 | Rebind the instantiation to different generic entities. | [`Declarations.rebound`](../LeanVHDLTest/Simulation/Declarations.lean#L88) |
| 7.4 | Evaluate a generic delay and reject a duplicate disconnection specification. | [`Guards.genericDelay`](../LeanVHDLTest/Simulation/Guards.lean#L240) · [`Guards.duplicateDelay`](../LeanVHDLTest/Simulation/Guards.lean#L332) |

## 8. Names

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 8.1 | Resolve an overloaded name in the requested context. | [`Names.overloadTests`](../LeanVHDLTest/ResolvedCore/Names.lean#L87) |
| 8.2 | Find local declarations before looking in enclosing regions. | [`Names.scopeTests`](../LeanVHDLTest/ResolvedCore/Names.lean#L40) |
| 8.3 | Select a hidden declaration through its package and view a subobject by alias. | [`Language.names`](../LeanVHDLTest/Simulation/Language.lean#L121) |
| 8.4 | Index an array-valued result of a parameterless function. | [`Generics.indexCase`](../LeanVHDLTest/Simulation/Generics.lean#L121) |
| 8.5 | Copy overlapping slices and check the bounds of the intermediate slice. | [`Arrays.slicesDecls`](../LeanVHDLTest/Simulation/Arrays.lean#L64) · [`Arrays.sliceIndexTargetDecls`](../LeanVHDLTest/Simulation/Arrays.lean#L75) |
| 8.6 | Select the correct declared object for a user attribute. | [`Language.attributes`](../LeanVHDLTest/Simulation/Language.lean#L251) |
| 8.7 | Keep external names in one instance distinct from its sibling. | [`Language.externalNames`](../LeanVHDLTest/Simulation/Language.lean#L157) |
| 8.7 | Reindex a package signal through a package-qualified external name. | [`Language.packagePaths`](../LeanVHDLTest/Simulation/Language.lean#L227) |

## 9. Expressions

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 9.1 | Check types and constraints of expression results independently of the target. | [`Semantic.numericAndConstraints`](../LeanVHDLTest/ResolvedCore/Semantic.lean#L190) |
| 9.2 | Resolve a universal base with an INTEGER exponent. Accept a different exponent type only with its own overload. | [`Powers.cases`](../LeanVHDLTest/Simulation/Powers.lean#L84) |
| 9.2 | Resolve overloaded operators using the operand types. | [`Generics.typesCase`](../LeanVHDLTest/Simulation/Generics.lean#L51) |
| 9.2 | Use the implicit matching operation even when a user operator is visible. | [`Language.cases`](../LeanVHDLTest/Simulation/Language.lean#L95) |
| 9.2 | Retain the word range when joining two arrays during initialization and in a function. | [`CompositeBounds.concatenation`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L158) |
| 9.2 | Slice the result of `not` and `and` using the left array operand’s range. | [`CompositeBounds.functions`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L63) |
| 9.3 | Use the left bound of the generic index type for a string or positional aggregate. | [`ArrayAssociations.genericIndex`](../LeanVHDLTest/Simulation/ArrayAssociations.lean#L147) |
| 9.3 | Evaluate a sequence association once when determining the result length. | [`ArrayAssociations.sequenceOnce`](../LeanVHDLTest/Simulation/ArrayAssociations.lean#L85) |
| 9.3 | Check the length of a value associated with a dynamic choice. | [`ArrayAssociations.dynamicChoice`](../LeanVHDLTest/Simulation/ArrayAssociations.lean#L62) |
| 9.3 | Reject an allocator that supplies neither a field constraint nor an initial value. | [`CompositeBounds.invalid`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L210) |
| 9.4 | Recompute a comparison involving a power when the signal exponent changes. | [`Powers.cases`](../LeanVHDLTest/Simulation/Powers.lean#L84) |
| 9.4 | Reject a dynamically indexed signal where a static signal name is required. | [`Language.negatives`](../LeanVHDLTest/Simulation/Language.lean#L437) |
| 9.5 | Distinguish integer and real universal operands when resolving a call. | [`LanguageCalls.literalProfiles`](../LeanVHDLTest/Simulation/LanguageCalls.lean#L119) |

## 10. Sequential statements

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 10.1 | Recover the statement following a suspended subprogram call. | [`Sequential.suspendedCall`](../LeanVHDLTest/Simulation/Sequential.lean#L89) |
| 10.2 | Resume on any of three clock events or on the wait timeout while all three clocks are stopped. Check all simultaneous edges in one activation. | [`Bench.observe`](../LeanVHDLTest/Simulation/FIFOChain/Bench.lean#L71) · [`Bench.cases`](../LeanVHDLTest/Simulation/FIFOChain/Bench.lean#L169) |
| 10.2 | Keep the deadline after a false condition. Cancel it when the wait resumes early. | [`Collisions.deadline`](../LeanVHDLTest/Simulation/Collisions.lean#L185) |
| 10.2 | Resume once for simultaneous events and an expiring timeout. | [`Delay.simultaneous`](../LeanVHDLTest/Simulation/Delay.lean#L94) |
| 10.2 | Do not test the wait condition on entry. Observe the explicit sensitivity set. | [`Clocked.waits`](../LeanVHDLTest/Simulation/Clocked.lean#L114) |
| 10.3 | Skip report and severity expressions for a true assertion. | [`Messages.defaults`](../LeanVHDLTest/Simulation/Messages.lean#L56) |
| 10.4 | Preserve the originating statement and the caller's process identity. | [`Messages.examples`](../LeanVHDLTest/Simulation/Messages.lean#L29) |
| 10.5 | Update multiple disjoint byte slices of the same RAM word in one process activation. Preserve every unselected byte. | [`Bench.masks`](../LeanVHDLTest/Simulation/SharedMemory/Bench.lean#L108) |
| 10.5 | Filter or preserve pulses as requested by the delay mechanism. | [`Delay.pulses`](../LeanVHDLTest/Simulation/Delay.lean#L37) · [`Delay.marking`](../LeanVHDLTest/Simulation/Delay.lean#L53) |
| 10.5 | Apply selected and conditional force assignments and release the specified side. | [`Force.checkSelected`](../LeanVHDLTest/Simulation/Force.lean#L121) · [`Force.checkConditional`](../LeanVHDLTest/Simulation/Force.lean#L106) · [`Force.checkReleaseOut`](../LeanVHDLTest/Simulation/Force.lean#L470) |
| 10.5 | Reject an aggregate target for FORCE and an out-of-range value. | [`Force.checkAggregate`](../LeanVHDLTest/Simulation/Force.lean#L348) · [`Force.checkBounds`](../LeanVHDLTest/Simulation/Force.lean#L389) |
| 10.6 | Observe variable assignment immediately and scheduled signal assignment later. | [`Sequential.dispatch`](../LeanVHDLTest/Simulation/Sequential.lean#L55) |
| 10.6 | Check matching choices for a selected variable assignment. | [`Language.matching`](../LeanVHDLTest/Simulation/Language.lean#L61) |
| 10.6 | Check each dimension of a matrix inside a record during variable assignment. | [`CompositeBounds.invalid`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L210) |
| 10.7 | Retain the original destination and enforce its subtype on return. | [`Initialization.initializerCall`](../LeanVHDLTest/Simulation/Initialization.lean#L102) · [`Sequential.diagnostics`](../LeanVHDLTest/Simulation/Sequential.lean#L271) |
| 10.8 | Execute the selected branch of a clocked process. | [`Clocked.captures`](../LeanVHDLTest/Simulation/Clocked.lean#L42) |
| 10.9 | Check ordinary and matching case choices and reject irreversible truncation. | [`Language.cases`](../LeanVHDLTest/Simulation/Language.lean#L95) · [`Language.negatives`](../LeanVHDLTest/Simulation/Language.lean#L437) |
| 10.10 | Preserve loop state across waits and leave the right loop at a labeled exit. | [`Sequential.loops`](../LeanVHDLTest/Simulation/Sequential.lean#L128) |
| 10.11 | Skip the first inner iteration with conditional NEXT. | [`Sequential.loops`](../LeanVHDLTest/Simulation/Sequential.lean#L128) |
| 10.12 | Leave the named outer loop from inside another loop. | [`Sequential.loops`](../LeanVHDLTest/Simulation/Sequential.lean#L128) |
| 10.13 | Return through recursive functions and suspended procedures. | [`Generics.recCase`](../LeanVHDLTest/Simulation/Generics.lean#L101) · [`Generics.procedureCase`](../LeanVHDLTest/Simulation/Generics.lean#L200) |
| 10.13 | Return a record with its actual field range and vary a local word width between calls. | [`CompositeBounds.functions`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L63) |
| 10.13 | Check a constrained function result before a comparison can discard its bounds. | [`CompositeBounds.invalid`](../LeanVHDLTest/Simulation/CompositeBounds.lean#L210) |
| 10.14 | Accept a NULL statement in a sequential branch. | [`Behavior.sequential`](../LeanVHDLTest/ResolvedCore/Behavior.lean#L73) |

## 11. Concurrent statements

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 11.1 | Determine which input signals the equivalent process reads. | [`Concurrent.sensitivity`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L294) |
| 11.2 | Select each guard by block instance and validate scalar disconnection delays. | [`Concurrent.guardInvariants`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L351) |
| 11.3 | Wake a process on an asynchronous reset while its clock is stopped. Discard the byte held between queues before the next rising edge. | [`Bench.cases`](../LeanVHDLTest/Simulation/FIFOChain/Bench.lean#L169) |
| 11.3 | Recompute forwarded operands in PROCESS(ALL) when the stage records passed to a function change. | [`Programs.forwarding`](../LeanVHDLTest/Simulation/Pipeline/Programs.lean#L23) |
| 11.3 | Include signals read only by messages in PROCESS(ALL) sensitivity. | [`Messages.sensitivity`](../LeanVHDLTest/Simulation/Messages.lean#L196) |
| 11.3 | Wake a postponed observer once for several deltas at the same time. | [`Scheduling.coalescing`](../LeanVHDLTest/Simulation/Scheduling.lean#L178) |
| 11.4 | Wake a concurrent procedure on its input signal. | [`LanguageCalls.concurrentCall`](../LeanVHDLTest/Simulation/LanguageCalls.lean#L146) |
| 11.5 | Wake a concurrent assertion on its condition and sample a postponed assertion after settlement. | [`Messages.sensitivity`](../LeanVHDLTest/Simulation/Messages.lean#L196) · [`Messages.observers`](../LeanVHDLTest/Simulation/Messages.lean#L161) |
| 11.6 | Execute a concurrent matching selection with a delayed transport waveform. | [`Language.matching`](../LeanVHDLTest/Simulation/Language.lean#L61) |
| 11.6 | Preserve the pending waveform for UNAFFECTED and exercise guarded selections. | [`Guards.unaffected`](../LeanVHDLTest/Simulation/Guards.lean#L264) · [`Guards.selectedVector`](../LeanVHDLTest/Simulation/Guards.lean#L200) |
| 11.7 | Route scalar leaves of individually associated composite ports. | [`Concurrent.compositeMaps`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L146) |
| 11.7 | Connect an entity through its component and configuration. | [`Concurrent.configurations`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L211) |
| 11.8 | Check iteration direction, branch selection and instance-local generic values. | [`Concurrent.genericsAndGenerates`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L59) |

## 12. Scope and visibility

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 12.1 | Distinguish declarations in different activation records. | [`Sequential.lexicalScope`](../LeanVHDLTest/Simulation/Sequential.lean#L232) |
| 12.2 | Resolve a captured variable in its lexical scope after suspension. | [`Generics.impureCase`](../LeanVHDLTest/Simulation/Generics.lean#L174) |
| 12.3 | Select the original declaration by an expanded name after local hiding. | [`LanguageCalls.expandedDefault`](../LeanVHDLTest/Simulation/LanguageCalls.lean#L19) |
| 12.4 | Check imported names and conflicts between visible declarations. | [`Names.importTests`](../LeanVHDLTest/ResolvedCore/Names.lean#L62) |
| 12.5 | Resolve multiple visible profiles and detect ambiguity. | [`Names.overloadTests`](../LeanVHDLTest/ResolvedCore/Names.lean#L87) |

## 13. Design units and libraries

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 13.1 | Attach a secondary unit to the appropriate primary unit. | [`Index.checkSecondary`](../LeanVHDLTest/Standard/Index.lean#L110) |
| 13.1 | Reject empty files and files containing only comments or vendor instructions. | [`Parser.designGrammar`](../LeanVHDLTest/Frontend/Parser.lean#L92) |
| 13.2 | Bind WORK separately for each source group and resolve a unit in a different library. | [`CommandLine.libraries`](../LeanVHDLTest/Simulation/CommandLine.lean#L115) · [`CommandLine.circuitLibraries`](../LeanVHDLTest/Simulation/CommandLine.lean#L389) |
| 13.2 | Check the implicit library environment of STANDARD and its clients. | [`Index.checkPackage`](../LeanVHDLTest/Standard/Index.lean#L58) · [`Index.checkConsumer`](../LeanVHDLTest/Standard/Index.lean#L80) |
| 13.3 | Resolve context declarations and detect context cycles. | [`Names.unitTests`](../LeanVHDLTest/ResolvedCore/Names.lean#L118) |
| 13.4 | Check imported context visibility in a consumer without leaking it to adjacent units. | [`Names.unitTests`](../LeanVHDLTest/ResolvedCore/Names.lean#L118) |
| 13.5 | Replace a primary or secondary unit and check the resulting active design. | [`Index.checkReplacement`](../LeanVHDLTest/Standard/Index.lean#L127) · [`Declarations.replacement`](../LeanVHDLTest/Simulation/Declarations.lean#L140) |

## 14. Elaboration and simulation

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 14.1 | Build a hierarchy with an equivalent process and a driver for a delayed assignment. | [`Concurrent.scalar`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L49) |
| 14.2 | Select a top configuration and validate the instance hierarchy. | [`Concurrent.configurations`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L211) · [`Concurrent.mutations`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L375) |
| 14.3 | Evaluate generic actuals in the caller and formal defaults in the child. | [`Initialization.interfaceInitial`](../LeanVHDLTest/Simulation/Initialization.lean#L257) |
| 14.3 | Take a formal package's values from the actual instance. | [`Generics.pkgformalCase`](../LeanVHDLTest/Simulation/Generics.lean#L140) |
| 14.4 | Commit effects of named constraints once in the declaring instance. | [`Language.boundEffects`](../LeanVHDLTest/Simulation/Language.lean#L592) |
| 14.4 | Evaluate a record field bound once and a function-local subtype once per recursive activation. | [`Language.activationBounds`](../LeanVHDLTest/Simulation/Language.lean#L619) |
| 14.4 | Avoid publishing messages twice when inferring result bounds. | [`Initialization.initialReports`](../LeanVHDLTest/Simulation/Initialization.lean#L74) |
| 14.4 | Keep shared receiver state, heap identity and file cursors through process startup. | [`Initialization.protectedHeap`](../LeanVHDLTest/Simulation/Initialization.lean#L407) · [`Initialization.privateFile`](../LeanVHDLTest/Simulation/Initialization.lean#L479) |
| 14.4 | Stop inside an initializer before a later failed file operation. | [`Language.initializerInterruption`](../LeanVHDLTest/Simulation/Language.lean#L577) |
| 14.4 | Replay a completed design with different stopping settings and file snapshots. | [`Language.fileCutoff`](../LeanVHDLTest/Simulation/Language.lean#L563) |
| 14.5 | Expand the selected generate alternatives and check the resulting drivers. | [`Concurrent.genericsAndGenerates`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L59) · [`Concurrent.mutations`](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L375) |
| 14.6 | Keep recursive frames separate and allocate fresh storage for local protected objects. | [`Generics.recCase`](../LeanVHDLTest/Simulation/Generics.lean#L101) · [`Storage.localCounter`](../LeanVHDLTest/Simulation/Storage.lean#L183) |
| 14.7 | Include the last delta at a physical time limit and distinguish the per-time and total update budgets. | [`CommandLine.budgets`](../LeanVHDLTest/Simulation/CommandLine.lean#L131) |
| 14.7 | Sample the old line value on coincident transmit and receive edges. Check the receive time with the sampling edge 10 ps earlier and later. | [`Frames.delivery`](../LeanVHDLTest/Simulation/UART/Frames.lean#L26) · [`Frames.cases`](../LeanVHDLTest/Simulation/UART/Frames.lean#L193) |
| 14.7 | Observe the old byte on the edge that sends it and fetches its replacement. Check all four transfer times against independent clock calculations. | [`Model.predict`](../LeanVHDLTest/Simulation/FIFOChain/Model.lean#L56) · [`Bench.stream`](../LeanVHDLTest/Simulation/FIFOChain/Bench.lean#L163) |
| 14.7 | Read the pending store on a simultaneous load from the same address. Cancel that store if reset arrives on its commit edge. | [`Programs.memory`](../LeanVHDLTest/Simulation/Pipeline/Programs.lean#L29) · [`Programs.cases`](../LeanVHDLTest/Simulation/Pipeline/Programs.lean#L71) |
| 14.7 | Sample simultaneous requests and a completion in separate clocked processes. Check both responses after the updates settle. | [`Bench.contention`](../LeanVHDLTest/Simulation/SharedMemory/Bench.lean#L116) · [`Bench.cancellations`](../LeanVHDLTest/Simulation/SharedMemory/Bench.lean#L132) |
| 14.7 | Sample the old pointer on simultaneous edges. Check the last accepted read against an independent clock calculation. | [`ClockDomains.stream`](../LeanVHDLTest/Simulation/ClockDomains.lean#L253) · [`ClockDomains.lastReadPs`](../LeanVHDLTest/Simulation/ClockDomains.lean#L237) |
| 14.7 | Observe the old RAM value at coincident read and write edges and the new value one delta later. | [`ClockDomains.cases`](../LeanVHDLTest/Simulation/ClockDomains.lean#L270) |
| 14.7 | Supply one intact composite per child to the resolver across a mix of direct and converted mappings. | [`PortBounds.mixedSources`](../LeanVHDLTest/Simulation/PortBounds.lean#L315) |
| 14.7 | Resolve simultaneous changes before sampling a shared bus, in both instance orders. | [`Collisions.handoff`](../LeanVHDLTest/Simulation/Collisions.lean#L22) |
| 14.7 | Sample reset one delta before, on and after a rising edge. Read the previous register value in the next stage. | [`Collisions.resets`](../LeanVHDLTest/Simulation/Collisions.lean#L119) |
| 14.7 | Distinguish a same-delta input conversion from an implicit assignment, including an indexed operand. | [`PortBounds.inputBounds`](../LeanVHDLTest/Simulation/PortBounds.lean#L233) · [`PortBounds.inertialInput`](../LeanVHDLTest/Simulation/PortBounds.lean#L273) · [`PortBounds.indexedOperand`](../LeanVHDLTest/Simulation/PortBounds.lean#L387) |
| 14.7 | Resolve the initial value and subsequent driver updates separately. | [`Language.resolution`](../LeanVHDLTest/Simulation/Language.lean#L328) |
| 14.7 | Run an impure output conversion on source activity, preserve shared state and respect assertion cutoffs. | [`PortConversions.conversionEffects`](../LeanVHDLTest/Simulation/PortConversions.lean#L253) · [`Language.conversionCutoff`](../LeanVHDLTest/Simulation/Language.lean#L710) |
| 14.7 | Read the same enclosing signal's STABLE timer at successive recursion depths before, during and after its interval. | [`Declarations.recursiveTimer`](../LeanVHDLTest/Simulation/Declarations.lean#L387) |
| 14.7 | Count transactions that leave the effective value unchanged. | [`Clocked.handoff`](../LeanVHDLTest/Simulation/Clocked.lean#L148) · [`Scheduling.attributes`](../LeanVHDLTest/Simulation/Scheduling.lean#L42) |
| 14.7 | Reject a postponed continuation that introduces a new delta. | [`Scheduling.diagnostics`](../LeanVHDLTest/Simulation/Scheduling.lean#L234) |

## 15. Lexical elements

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 15.1 | Preserve multibyte source spans across parsing and reconstruction. | [`Parser.sourceSpans`](../LeanVHDLTest/Frontend/Parser.lean#L81) |
| 15.2 | Differentiate graphic characters, invalid characters and line boundaries. | [`Parser.lexicalBoundaries`](../LeanVHDLTest/Frontend/Parser.lean#L112) |
| 15.3 | Require a separator in 10 ns and recognize the length field of a bit string. | [`Parser.lexicalBoundaries`](../LeanVHDLTest/Frontend/Parser.lean#L112) |
| 15.4 | Reject empty extended names and preserve escaped names with spaces. | [`Parser.lexicalBoundaries`](../LeanVHDLTest/Frontend/Parser.lean#L112) |
| 15.5 | Read decimal and based literals and reject an exponent without digits. | [`Parser.unitTests`](../LeanVHDLTest/Frontend/Parser.lean#L130) |
| 15.6 | Distinguish a character literal from an attribute prefix. | [`Parser.unitTests`](../LeanVHDLTest/Frontend/Parser.lean#L130) |
| 15.7 | Handle doubled quotes and a quotation terminator inside a string. | [`Parser.unitTests`](../LeanVHDLTest/Frontend/Parser.lean#L130) · [`Parser.quotedStringTerminator`](../LeanVHDLTest/Frontend/Parser.lean#L205) |
| 15.8 | Extend and truncate bit strings and reject a width that would discard a significant bit. | [`Language.literals`](../LeanVHDLTest/Simulation/Language.lean#L44) · [`Language.negatives`](../LeanVHDLTest/Simulation/Language.lean#L437) |
| 15.9 | Preserve comments, including a quotation terminator inside a block comment. | [`Parser.quotedBlockTerminator`](../LeanVHDLTest/Frontend/Parser.lean#L209) |
| 15.10 | Reject a reserved word in the directive identifier position. | [`Directives.vendor`](../LeanVHDLTest/Frontend/Directives.lean#L26) |
| 15.11 | Preserve a vendor line and distinguish a directive from quoted or commented text. | [`Directives.vendor`](../LeanVHDLTest/Frontend/Directives.lean#L26) |
| 15.11 | Ensure a directive inside a quotation cannot terminate the Lean command early. | [`Parser.directiveTerminator`](../LeanVHDLTest/Frontend/Parser.lean#L212) |

## 16. Predefined environment and standard packages

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 16.1 | Index all embedded library units with their original prerequisites. | [`Index.checkCatalog`](../LeanVHDLTest/Standard/Index.lean#L175) |
| 16.2 | Check 'ACTIVE on each register and memory element in the update delta, including writes that repeat the old value. | [`Bench.transactions`](../LeanVHDLTest/Simulation/Pipeline/Bench.lean#L50) · [`Programs.independent`](../LeanVHDLTest/Simulation/Pipeline/Programs.lean#L35) |
| 16.2 | Distinguish a whole delayed transaction from an event on one selected bit. | [`Delayed.delayedBit`](../LeanVHDLTest/Simulation/Delayed.lean#L22) · [`Delayed.delayedActivity`](../LeanVHDLTest/Simulation/Delayed.lean#L50) · [`Delayed.delayedActivityControl`](../LeanVHDLTest/Simulation/Delayed.lean#L65) |
| 16.2 | Preserve the selected bounds through empty arrays and nested signal parameters. | [`Delayed.delayedBounds`](../LeanVHDLTest/Simulation/Delayed.lean#L170) · [`Delayed.delayedParameter`](../LeanVHDLTest/Simulation/Delayed.lean#L150) |
| 16.2 | Update nested signal attributes in dependency order. Restart a timer on its expiry boundary. | [`Scheduling.nested`](../LeanVHDLTest/Simulation/Scheduling.lean#L110) · [`Scheduling.expiry`](../LeanVHDLTest/Simulation/Scheduling.lean#L53) |
| 16.2 | Preserve subtype marks in function and procedure paths. | [`LanguageCalls.functionPath`](../LeanVHDLTest/Simulation/LanguageCalls.lean#L74) · [`LanguageCalls.procedurePath`](../LeanVHDLTest/Simulation/LanguageCalls.lean#L52) |
| 16.3 | Validate the predefined types, bounds and service profiles. | [`Bootstrap.bounds`](../LeanVHDLTest/Standard/Bootstrap.lean#L47) · [`Bootstrap.services`](../LeanVHDLTest/Standard/Bootstrap.lean#L176) |
| 16.4 | Keep the caller's input cursor and test failed field reads during initialization. | [`Language.suppliedFile`](../LeanVHDLTest/Simulation/Language.lean#L536) · [`Initialization.failedField`](../LeanVHDLTest/Simulation/Initialization.lean#L593) |
| 16.5 | Check the DELAY_LENGTH result type and evaluate the resolution during initialization and simulation, even with a local homonym. | [`Bootstrap.resolutionProfile`](../LeanVHDLTest/Standard/Bootstrap.lean#L190) · [`Declarations.resolutionLimit`](../LeanVHDLTest/Simulation/Declarations.lean#L244) |
| 16.5 | Honor STOP inside a nested call and FINISH on a clock edge. | [`Termination.nestedStop`](../LeanVHDLTest/Simulation/Termination.lean#L29) · [`Termination.clockedFinish`](../LeanVHDLTest/Simulation/Termination.lean#L46) |
| 16.6 | Check binary64 math and the complex arithmetic examples. | [`Math.checkBinary64`](../LeanVHDLTest/Standard/Math.lean#L234) · [`Math.cases`](../LeanVHDLTest/Standard/Math.lean#L226) |
| 16.7 | Check all scalar logic combinations and resolution. | [`Logic.checkPairs`](../LeanVHDLTest/Standard/Logic.lean#L105) · [`Logic.resolution`](../LeanVHDLTest/Standard/Logic.lean#L71) |
| 16.8 | Exercise signed and unsigned pairs and reject implicit conversions between numeric families. | [`Numeric.checkPairs`](../LeanVHDLTest/Standard/Numeric.lean#L90) · [`NumericFamilies.checkMixedFamilies`](../LeanVHDLTest/Standard/NumericFamilies.lean#L332) |
| 16.9 | Resolve both IEEE contexts with the correct prerequisites. | [`Index.checkCatalog`](../LeanVHDLTest/Standard/Index.lean#L175) · [`NumericFamilies.benches`](../LeanVHDLTest/Standard/NumericFamilies.lean#L325) |
| 16.10 | Check rounding, fixed-point reads and failures. | [`Fixed.checkRounding`](../LeanVHDLTest/Standard/Fixed.lean#L39) · [`Fixed.checkFailedReads`](../LeanVHDLTest/Standard/Fixed.lean#L439) |
| 16.11 | Check nearest rounding and finite floating-point values. | [`Floating.nearest`](../LeanVHDLTest/Standard/Floating.lean#L32) · [`Floating.checkFinite`](../LeanVHDLTest/Standard/Floating.lean#L43) |

## 24. Standard tool directives

| Clause | What the check observes | Tests |
| --- | --- | --- |
| 24.1 | Parse plaintext specifications and reject missing, duplicate and misordered fields. | [`Directives.envelopes`](../LeanVHDLTest/Frontend/Directives.lean#L83) |
| 24.1 | Round-trip both required encodings across line and padding boundaries. | [`Directives.encodings`](../LeanVHDLTest/Frontend/Directives.lean#L39) |
| 24.1 | Reject a provider that substitutes a different recipient. | [`Directives.run`](../LeanVHDLTest/Frontend/Directives.lean#L307) |
| 24.1 | Validate multiple key blocks, a separate digest and the eighth nesting boundary. | [`Directives.recipients`](../LeanVHDLTest/Frontend/Directives.lean#L155) · [`Directives.nested`](../LeanVHDLTest/Frontend/Directives.lean#L143) |
| 24.1 | Acquire and release grants in the correct phase, including on exceptions. | [`Directives.licenses`](../LeanVHDLTest/Frontend/Directives.lean#L114) |
| 24.1 | Keep failures and authorization errors distinct without returning source or waveforms. | [`Directives.protectedExecution`](../LeanVHDLTest/Frontend/Directives.lean#L101) |
| 24.1 | Check external reads, updates and conflicting grants in a partially encrypted architecture. | [`Directives.viewports`](../LeanVHDLTest/Frontend/Directives.lean#L193) |
| 24.1 | Distinguish a shadowing variable, an alias of the protected signal and an OUT actual. | [`Directives.viewportScope`](../LeanVHDLTest/Frontend/Directives.lean#L208) |
| 24.1 | Apply the original signal’s permissions to an external name and an alias target. | [`Directives.viewportReferences`](../LeanVHDLTest/Frontend/Directives.lean#L239) |
| 24.1 | Allow input and output actuals only in the permitted direction across two files. | [`Directives.viewportPorts`](../LeanVHDLTest/Frontend/Directives.lean#L254) |
| 24.1 | Allow an initializer to read a child’s signal when the parent’s namesake is write-only. Deny a read of the parent’s signal. | [`Directives.viewportBindings`](../LeanVHDLTest/Frontend/Directives.lean#L284) |
| 24.1 | Read an independently generated AES vector and compare ciphertext from repeated CBC encryption. | [`Test.independent`](../tools/protect/Test.lean#L55) · [`Test.symmetric`](../tools/protect/Test.lean#L40) |
| 24.1 | Check RSA and symmetric recipient keys, signature verification and missing or disallowed signatures. | [`Test.signedEnvelopes`](../tools/protect/Test.lean#L80) |
