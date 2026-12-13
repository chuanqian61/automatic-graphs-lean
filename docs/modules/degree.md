# Degree bounds and regular-coloring algorithms

First-difference positions, degree growth and bounded-degree regular palettes.

[All topics](../MODULES.md) · [Theorem index](../THEOREMS.md) · [Repository home](../../README.md)

This is a reading classification, not a new import hierarchy. All source paths and compile order remain unchanged. Declaration counts are from the archived kernel audit, including generated declarations.

| Module (source) | Direct project imports | Audited theorem declarations |
|---|---|---:|
| [`DegreePalette`](../../lean/DegreePalette.lean) | [`PredDFA`](../../lean/PredDFA.lean) | 23 |
| [`OutputGrowth`](../../lean/OutputGrowth.lean) | [`CliqueDecision`](../../lean/CliqueDecision.lean) | 50 |
| [`LinearDegree`](../../lean/LinearDegree.lean) | [`OutputGrowth`](../../lean/OutputGrowth.lean), [`RawHistory`](../../lean/RawHistory.lean) | 34 |
| [`RealDegree`](../../lean/RealDegree.lean) | [`LinearDegree`](../../lean/LinearDegree.lean), [`ReversibleTape`](../../lean/ReversibleTape.lean) | 20 |
| [`GapBound`](../../lean/GapBound.lean) | [`Decision`](../../lean/Decision.lean) | 23 |
| [`GapDecide`](../../lean/GapDecide.lean) | [`GapBound`](../../lean/GapBound.lean), [`Enumeration`](../../lean/Enumeration.lean) | 9 |
| [`GapLive`](../../lean/GapLive.lean) | [`GapDecide`](../../lean/GapDecide.lean) | 17 |
| [`GapScan`](../../lean/GapScan.lean) | [`GapLive`](../../lean/GapLive.lean) | 12 |
| [`GapGraph`](../../lean/GapGraph.lean) | [`GapScan`](../../lean/GapScan.lean), [`PredDFA`](../../lean/PredDFA.lean) | 11 |
| [`GapPlaces`](../../lean/GapPlaces.lean) | [`GapGraph`](../../lean/GapGraph.lean) | 11 |
| [`GapColors`](../../lean/GapColors.lean) | [`GapPlaces`](../../lean/GapPlaces.lean), [`GraphFiniteness`](../../lean/GraphFiniteness.lean) | 6 |
| [`GapDegree`](../../lean/GapDegree.lean) | [`GapColors`](../../lean/GapColors.lean), [`DegreePalette`](../../lean/DegreePalette.lean) | 7 |
| [`GapCombined`](../../lean/GapCombined.lean) | [`GapDegree`](../../lean/GapDegree.lean), [`OutputGrowth`](../../lean/OutputGrowth.lean) | 8 |
| [`GapMarked`](../../lean/GapMarked.lean) | [`GapPlaces`](../../lean/GapPlaces.lean) | 13 |
