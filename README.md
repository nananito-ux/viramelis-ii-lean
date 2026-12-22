# VIRAMELIS II — Lean verification of fixed-basis quantum readout

[![Lean proofs](https://github.com/nananito-ux/viramelis-ii-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/nananito-ux/viramelis-ii-lean/actions/workflows/lean.yml) [![Palomar preflight](https://github.com/nananito-ux/viramelis-ii-lean/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/nananito-ux/viramelis-ii-lean/actions/workflows/palomar-preflight.yml)

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-22-000033.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000033)

**Palomar registration:** [PALOMAR-2026-12-22-000033 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000033&version=1), registered 22 December 2026 on the exact source commit [`155f097f188eda1fa2a365e5362b8ba963be7e3e`](https://github.com/nananito-ux/viramelis-ii-lean/tree/155f097f188eda1fa2a365e5362b8ba963be7e3e). The four comparator statements passed Lean and independent kernels con-ron and nanoda; the automated editorial review found no blocking problem. This registration does not establish novelty or human peer review.

Formal development accompanying Viktor Diakin, *The Complexity of Choosing Local Bases for Zero-Error Quantum Readout*, Viramelis Laboratory, [Hexagon 2611.01068v1](https://hexagonmath.org/2611.01068v1) (25 Nov 2026).

**Scope:** the paper-specific polynomial-verifier and many-one reduction arguments of Theorem 1, the structural graph and one-broadcast constructions, and the quantum pair-separation criteria of Lemma 2 in the stated normalized four-ray model. This repository does not formalize every result in the manuscript (in particular the separate COL hardness, finite-round LOCC normal form, enumeration results, FPT and explicit-list results are not claimed here). It is not a proof of novelty or peer review.

## Core checked claims

- `TM2Bridge.check_coNP_twoWords`: the complement of CHECK has a polynomially bounded two-word certificate and an actual standard Mathlib finite-stack machine verifier.
- `FixTM2.fix_sigma2P_threeWords`: FIX has a polynomially bounded existential word followed by two jointly bounded universal words, with an actual standard polynomial-time verifier.
- `ComplexityCertificate.fromCircuitTautology`: the exact polynomial-time many-one reduction from explicit Boolean MUX-circuit tautology to CHECK.
- `ComplexityCertificate.fromExistsForall`: the exact polynomial-time many-one reduction from explicit existential-universal Boolean MUX-circuit truth to FIX.
- `ComplexityCertificate.target_complexity_certificate`: these four target-side results bundled together. The reductions are total on raw Boolean strings, including malformed inputs; their output and time bounds are verified in Mathlib's `TM2ComputableInPolyTime` model.
- `SourceEncodingBound.fix_encoding_upper` and `check_encoding_upper`: polynomial size of the explicit unary circuit representation.
- `DataRealization.graph_crosses`, `graph_simple`, `slot_injective`, `colliding_data_endpoints` and `FlagPaths` lemmas: bipartition, absence of repeated undirected edges, incidence bound by three slots, disjoint data terminals, and flag path construction.
- `MarkProgram.one_broadcast_decoder`: zero-error decoder on each flag layer in the abstract support model, with the control outcome selecting the remaining bases.
- `BornMeasure.sharp_decoder_of_perfect_decoder`: local product POVMs can be replaced by one sharp basis per register when they perfectly distinguish all messages.
- `ComplexCollective.graph_col_iff_complex`, `event_graph_col_necessary`: complex finite joint measurement criterion and grouping measurable outcomes into decoded-message effects. `four_law_product_summary` additionally preserves finite product singularity with at most 64 common local codes.

## Classical complexity premise

The source languages are explicit circuit tautology and two-block quantified circuit truth. Their conventional completeness follows from Boolean satisfiability and the polynomial hierarchy ([Cook, 1971](https://doi.org/10.1145/800157.805047); [Stockmeyer, 1976](https://research.ibm.com/publications/the-polynomial-time-hierarchy)). Topologically ordered Boolean circuits can be represented by MUX gates with constants: AND(a,b)=ITE(a,b,0), OR(a,b)=ITE(a,1,b), NOT(a)=ITE(a,0,1). Renumber explicitly listed inputs/gates and references, and add an unused existential bit when needed. The Lean encoding-length bounds show that unary references do not introduce exponential growth. The verifier characterizations use fixed unambiguous multiword encodings. The graph decoder accepts any positive vertex count with a valid root and explicit edge occurrences, including the degenerate one-vertex case; the manuscript treats graphs with at least two vertices. The scoped language statements use the actual raw-bit decoder rather than asserting that all alternative encodings or promises have been independently mechanized. These conventional source-completeness and class-equivalence facts are the external classical complexity premise; this repository does **not** claim a machine-checked proof of Cook–Levin, Stockmeyer's theorem, or every equivalent definition of these classes. No extra axiom is inserted into Lean for that premise.

## Reproduction

Lean toolchain: 4.36.0. Mathlib: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

From a fresh checkout with Elan:

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Viramelis_II_EndToEndAudit.lean
lake env lean -DwarningAsError=true Viramelis_II_PaperClaimsAudit.lean
```

All proofs use the ordinary Lean axioms `propext`, `Classical.choice`, and `Quot.sound` as applicable. The audit declarations print their actual axiom dependencies; no `sorryAx` or custom axioms are permitted.

Author of the manuscript: Viktor Diakin. License: CC BY 4.0 (see LICENSE).

## Palomar statement specification

`Challenge.lean` is standalone (only pinned Mathlib imports), with four intentional proof holes. Its explicit definitions reproduce the corresponding proof-project encodings; the standalone circuit evaluator and gate-triple parser use explicit folds and the source header parser uses indexed fields. Their equivalence to the original evaluator, decoder and source languages is proved in Solution.lean. `Solution.lean` supplies the four proved statements from the development. The Comparator configuration compares precisely these four statements, not the remaining results of the paper. The four comparator statements are registered at Palomar in the pinned record linked above.

The separate Palomar preflight workflow calls the registry's pinned full reusable mechanical verification. A successful preflight is not a registry entry or peer review; registration is a separate author-authorized process.
