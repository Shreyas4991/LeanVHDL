<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Circuit syntax and timing semantics

`Circuit Primitive I O` is a deep embedding with typed input/output interfaces.
Each port carries its original name, mode, path, origin and optional resolved
object/subtype reference. `Source.capture` retains the complete checked design
alongside the component's declarations, generics, local objects and ports. The
IDs in metadata refer to that source context; spelling alone never identifies a
wire. Composite ports retain their full subtype and are not silently flattened.

## Sources for the inductive type

The declaration in `Basic.lean` cites the following work directly:

1. João Paulo Pizani Flor, Wouter Swierstra and Yorick Sijsling.
   **Pi-Ware: Hardware Description and Verification in Agda.** TYPES 2015,
   proceedings published 2018, LIPIcs 69, 9:1–9:27.
   [Paper and publication record](https://doi.org/10.4230/LIPIcs.TYPES.2015.9).
   Section 3, Listing 2 gives an indexed circuit datatype with gates, plugs,
   serial/parallel composition and a delayed loop.
2. Thomas Braibant. **Coquet: a Coq library for verifying hardware.** CPP 2011,
   LNCS 7086, pp. 330–345.
   [Author's preprint](https://arxiv.org/abs/1108.4253),
   [published paper](https://doi.org/10.1007/978-3-642-25379-9_24).
   Sections 2.4–2.5, Figures 3–4 give the closest structural precedent: a
   technology-parametric, interface-indexed syntax and relational interpretation.
3. Ross Paterson. **Arrows and computation.** Chapter 10 in Jeremy Gibbons and
   Oege de Moor (eds.), *The Fun of Programming*, 2003, pp. 201–222.
   [Book's companion page](https://www.cs.ox.ac.uk/publications/books/fop/),
   [contents](https://www.cs.ox.ac.uk/people/jeremy.gibbons/publications/fop-preface.pdf).
   This supplies the arrow perspective on typed composition and routing.
4. Conal Elliott. **Compiling to categories.** ICFP **2017**.
   [Author's paper page](https://conal.net/papers/compiling-to-categories/).
   The relevant idea is to interpret a shared compositional language in different
   categories, including a category of hardware circuits.
5. Conal Elliott. **Timely Computation.** ICFP **2023**, *Proceedings of the ACM
   on Programming Languages* 7, article 219, 25 pages.
   [Author's paper page](https://conal.net/papers/timely-computation/),
   [paper](https://conal.net/papers/timely-computation/paper.pdf).
   This motivates maintaining timing specifications and correctness proofs
   compositionally, and reasoning about when continuous signals represent
   discrete values. Section 14 also presents a simple syntactic category.

| This constructor | Closest precedent |
| --- | --- |
| `primitive` | Coquet `Atom`; Pi-Ware `Gate` |
| `wire` | Coquet `Plug`; Pi-Ware `Plug` |
| `comp` | Coquet `Ser`; serial composition in Pi-Ware and arrows |
| `tensor` | Coquet `Par`; parallel composition in Pi-Ware and categories |
| `feedback` | Coquet `Loop`; Pi-Ware `DelayLoop`, adapted to an initialized positive physical delay |
| `named` | Source/hierarchy metadata added for this VHDL development |

These are design influences, not a claim that this development reproduces their
full libraries or theorems. Our port carriers may differ by port. Structural
wiring only selects ports or constants; computation is an explicit primitive.
Feedback has an initial history and positive delay. Existence and uniqueness
remain obligations for a general feedback body.

## Interpretation

`Circuit.denote` interprets the same syntax using primitive relations between
dense-time histories (`ℝ → A`). Sequential composition hides an intermediate
history; parallel composition keeps the two sets of ports separate. Names and
source metadata remain in syntax while `named` is transparent to behavior.

`Timing.Combinational` associates a delay window with **every input/output port
pair**. There are two distinct contracts:

* `sampled` allows each output to use independently selected input sample times
  within the corresponding delay windows. This is a nondeterministic transport
  assumption. It can permit chattering within uncertain transition regions.
* `settling` guarantees the logical output after all relevant inputs have remained
  stable for their maximum delays. Transients and short-pulse rejection remain
  unconstrained. This contract alone cannot establish a pulse-width bound.

The sampled contract implies the settling contract. Both admit an output for
every input history. `Implements` requires feasibility as well as correctness,
so an inconsistent model cannot prove a property vacuously. `History` also
provides real-valued settling and envelope predicates for mixed-signal contracts.
Dense time alone imposes no continuity or
regularity condition on a waveform.

The foundation proves serial associativity, identity, parallel/serial interchange,
compositional refinement and causality, a guarded-register equation, and per-port
settling bounds. The [generator](Netlist/README.md) now extracts a supported
feed-forward Boolean RTL subset into `Circuit`, with connection and trace lemmas.
Nominal VHDL `after` clauses and a successful GHDL simulation do not establish
the assumed physical timing contracts.

The shared [timing modules](../Timing) define histories, relations, delays and
gate contracts in `LeanVHDL.Timing`. Import `LeanVHDL.CircuitIR` for the
circuit model and generator. CircleanN adds sampling, encoding and pulse proofs.
