# Reading guide

[Repository home](../README.md) · [Full theorem index](THEOREMS.md) · [All modules](MODULES.md)

For a first visit, start with the core classification, not the 239-file source directory. The following paths are thematic reading sequences, not a claim that each successive file directly imports the preceding one.

## Suggested reading order

### 1. Core classification

Start with the joint statement, then the explicit conclusions concerning the three published conjectures.

[`V05.main_classifications`](../lean/ClassificationV05.lean#L33) → [`V05.conjectures_7_1_to_7_3`](../lean/ConjecturesV05.lean#L10)

[Browse the topic’s full module list](modules/overview.md).

### 2. Clique boundedness

Read the abstract slot construction, its word-level semantics, and the standard numerical completeness theorem.

[`Slots.equivalence`](../lean/Slots.lean#L294) → [`BC73Raw.bc73_raw_exact`](../lean/RawGraph.lean#L209) → [`PrimClique.bcl_sigma_complete`](../lean/StandardBCL.lean#L86)

[Browse the topic’s full module list](modules/cliques.md).

### 3. Regular coloring and separation

Distinguish ordinary two-colorability from finite-state colorability; the rectangle count depends on separation direction.

[`ScopeEnd.tape_regular_color_iff`](../lean/ScopeEnd.lean#L37) → [`V05.RC_sigma_complete`](../lean/ClassificationV05.lean#L17) → [`V05.RS_sigma_complete`](../lean/ClassificationV05.lean#L20) → [`RectNumbers.exact_costs`](../lean/RectNumbers.lean#L100)

[Browse the topic’s full module list](modules/regular.md).

### 4. Ordinary finite coloring

Follow amplification, palette control, the effective FIN reduction, and its universal chromatic-profile extension.

[`FCShift.amplify`](../lean/FCShift.lean#L134) → [`AutoGraphs.paletteColorable`](../lean/ExactPalette.lean#L43) → [`FCComplete.reduction`](../lean/FCComplete.lean#L78) → [`FCComplete.sigmaTwoComplete`](../lean/FCComplete.lean#L100) → [`FCUniversalProfile.universal`](../lean/FCUniversalProfile.lean#L32)

[Browse the topic’s full module list](modules/ordinary.md).

### 5. Degree and first differences

Read the positive regular-coloring criterion and the separate linear-degree hardness construction.

[`Gap.bounded_reg`](../lean/GapColors.lean#L84) → [`Gap.sublinear_colors`](../lean/GapCombined.lean#L62) → [`JRealized.linear_hard`](../lean/JCat.lean#L42)

[Browse the topic’s full module list](modules/degree.md).

### 6. Forests and fixed ports

Read the two strengthened constructions separately; do not combine their promises with the linear-degree family.

[`WideBinary.forest_hard`](../lean/WideHard.lean#L70) → [`FixedSource.fixed_ports_PR`](../lean/WidePorts.lean#L53)

[Browse the topic’s full module list](modules/forests.md).

## Verification and provenance

- [Original module order](../order.txt) and [source integrity manifest](../SOURCE_SHA256SUMS) are authoritative for replay.
- [Direct dependencies (TSV)](DEPENDENCIES.tsv) is derived from actual source import statements.
- [Module audit](../audit/module_audit.tsv) and [axiom dependencies](../audit/axiom_dependencies.tsv) are the original audit records, including generated declarations.
- [Reproduction instructions](../README.md#reproduce-the-proofs) explain the pinned Lean and Mathlib setup.
- The documentation reorganization is not a new Lean kernel check.
