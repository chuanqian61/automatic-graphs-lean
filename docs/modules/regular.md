# Regular coloring and recognizable separation

Shifted histories, finite-state collision, exact rectangle counts and effective regular coloring reductions.

[All topics](../MODULES.md) · [Theorem index](../THEOREMS.md) · [Repository home](../../README.md)

This is a reading classification, not a new import hierarchy. All source paths and compile order remain unchanged. Declaration counts are from the archived kernel audit, including generated declarations.

| Module (source) | Direct project imports | Audited theorem declarations |
|---|---|---:|
| [`History`](../../lean/History.lean) | [`Finite`](../../lean/Finite.lean) | 56 |
| [`SymmetricChains`](../../lean/SymmetricChains.lean) | [`Enumeration`](../../lean/Enumeration.lean) | 53 |
| [`RectangleExact`](../../lean/RectangleExact.lean) | [`SymmetricChains`](../../lean/SymmetricChains.lean) | 68 |
| [`Fit`](../../lean/Fit.lean) | [`History`](../../lean/History.lean) | 15 |
| [`Collision`](../../lean/Collision.lean) | [`Automata`](../../lean/Automata.lean), [`Fit`](../../lean/Fit.lean) | 3 |
| [`RawHistory`](../../lean/RawHistory.lean) | [`Collision`](../../lean/Collision.lean) | 59 |
| [`RawScanners`](../../lean/RawScanners.lean) | [`RawHistory`](../../lean/RawHistory.lean) | 159 |
| [`RawOverlap`](../../lean/RawOverlap.lean) | [`RawScanners`](../../lean/RawScanners.lean) | 95 |
| [`RawAssembly`](../../lean/RawAssembly.lean) | [`RawOverlap`](../../lean/RawOverlap.lean) | 44 |
| [`RawParsing`](../../lean/RawParsing.lean) | [`RawAssembly`](../../lean/RawAssembly.lean) | 40 |
| [`RawPositive`](../../lean/RawPositive.lean) | [`RawParsing`](../../lean/RawParsing.lean) | 78 |
| [`RawShort`](../../lean/RawShort.lean) | [`RawPositive`](../../lean/RawPositive.lean) | 74 |
| [`RawReduction`](../../lean/RawReduction.lean) | [`RawShort`](../../lean/RawShort.lean), [`FixedBlocks`](../../lean/FixedBlocks.lean), [`TapePatterns`](../../lean/TapePatterns.lean), [`PredDFA`](../../lean/PredDFA.lean) | 67 |
| [`ScopeEnd`](../../lean/ScopeEnd.lean) | [`GraphFiniteness`](../../lean/GraphFiniteness.lean), [`NoPadding`](../../lean/NoPadding.lean), [`RawReduction`](../../lean/RawReduction.lean) | 13 |
| [`SeededReductions`](../../lean/SeededReductions.lean) | [`ScopeEnd`](../../lean/ScopeEnd.lean), [`BC73Public`](../../lean/BC73Public.lean), [`DFAImage`](../../lean/DFAImage.lean), [`DirectInput`](../../lean/DirectInput.lean) | 21 |
| [`C2Fixed`](../../lean/C2Fixed.lean) | [`SeededReductions`](../../lean/SeededReductions.lean) | 23 |
| [`C2Filter`](../../lean/C2Filter.lean) | [`C2Fixed`](../../lean/C2Fixed.lean) | 31 |
| [`PrimCursor`](../../lean/PrimCursor.lean) | [`PrimBC73`](../../lean/PrimBC73.lean), [`C2Filter`](../../lean/C2Filter.lean) | 6 |
| [`PrimC2`](../../lean/PrimC2.lean) | [`PrimCursor`](../../lean/PrimCursor.lean) | 5 |
| [`WireC2`](../../lean/WireC2.lean) | [`PrimC2`](../../lean/PrimC2.lean), [`WirePromise`](../../lean/WirePromise.lean) | 16 |
| [`StandardC2`](../../lean/StandardC2.lean) | [`WireC2`](../../lean/WireC2.lean) | 9 |
| [`PrimPaint`](../../lean/PrimPaint.lean) | [`PrimFeed`](../../lean/PrimFeed.lean), [`C2Fixed`](../../lean/C2Fixed.lean) | 32 |
| [`StrongC2`](../../lean/StrongC2.lean) | [`StandardC2`](../../lean/StandardC2.lean), [`PrimPaint`](../../lean/PrimPaint.lean) | 8 |
| [`FlatRS`](../../lean/FlatRS.lean) | [`FlatEmpty`](../../lean/FlatEmpty.lean), [`PrimConvolution`](../../lean/PrimConvolution.lean), [`PrimParse`](../../lean/PrimParse.lean) | 78 |
| [`PrimRegular`](../../lean/PrimRegular.lean) | [`FlatRS`](../../lean/FlatRS.lean), [`ClassificationAssembly`](../../lean/ClassificationAssembly.lean) | 20 |
| [`RectNumbers`](../../lean/RectNumbers.lean) | [`RectangleExact`](../../lean/RectangleExact.lean) | 15 |
| [`ExactC2`](../../lean/ExactC2.lean) | [`StrongC2`](../../lean/StrongC2.lean) | 26 |
