# Main classifications and strict hierarchy

The top-level statements and numerical upper/lower-bound assembly.

[All topics](../MODULES.md) · [Theorem index](../THEOREMS.md) · [Repository home](../../README.md)

This is a reading classification, not a new import hierarchy. All source paths and compile order remain unchanged. Declaration counts are from the archived kernel audit, including generated declarations.

| Module (source) | Direct project imports | Audited theorem declarations |
|---|---|---:|
| [`GraphFiniteness`](../../lean/GraphFiniteness.lean) | [`OrdinaryColor`](../../lean/OrdinaryColor.lean), [`RectangleExact`](../../lean/RectangleExact.lean) | 10 |
| [`NatUpper`](../../lean/NatUpper.lean) | [`NatCodec`](../../lean/NatCodec.lean) | 5 |
| [`ClassificationAssembly`](../../lean/ClassificationAssembly.lean) | [`StandardHalting`](../../lean/StandardHalting.lean), [`NatUpper`](../../lean/NatUpper.lean) | 13 |
| [`CliqueShort`](../../lean/CliqueShort.lean) | [`CliqueDecision`](../../lean/CliqueDecision.lean), [`StandardHalting`](../../lean/StandardHalting.lean) | 15 |
| [`PrimClique`](../../lean/PrimClique.lean) | [`PrimConvolution`](../../lean/PrimConvolution.lean), [`PrimListOps`](../../lean/PrimListOps.lean), [`PrimRowWidth`](../../lean/PrimRowWidth.lean), [`PrimParse`](../../lean/PrimParse.lean), [`ClassificationAssembly`](../../lean/ClassificationAssembly.lean) | 30 |
| [`StandardBCL`](../../lean/StandardBCL.lean) | [`StandardBC73`](../../lean/StandardBC73.lean), [`CliqueShort`](../../lean/CliqueShort.lean), [`PrimClique`](../../lean/PrimClique.lean) | 16 |
| [`PrimFiniteColorFinal`](../../lean/PrimFiniteColorFinal.lean) | [`PrimClique`](../../lean/PrimClique.lean) | 14 |
| [`V05StrictFinal`](../../lean/V05StrictFinal.lean) | [`ScopeEnd`](../../lean/ScopeEnd.lean) | 4 |
| [`ClassificationV05`](../../lean/ClassificationV05.lean) | [`StandardBCL`](../../lean/StandardBCL.lean), [`StrongC2`](../../lean/StrongC2.lean), [`PrimRegular`](../../lean/PrimRegular.lean), [`PrimFiniteColorFinal`](../../lean/PrimFiniteColorFinal.lean), [`V05StrictFinal`](../../lean/V05StrictFinal.lean), [`FCFIN`](../../lean/FCFIN.lean), [`FCComplete`](../../lean/FCComplete.lean) | 5 |
| [`ConjecturesV05`](../../lean/ConjecturesV05.lean) | [`StandardBC73`](../../lean/StandardBC73.lean), [`StandardC2`](../../lean/StandardC2.lean), [`V05StrictFinal`](../../lean/V05StrictFinal.lean) | 1 |
| [`StrictHierarchyV05`](../../lean/StrictHierarchyV05.lean) | [`ClassificationV05`](../../lean/ClassificationV05.lean) | 6 |
| [`CliqueNoBoundV05`](../../lean/CliqueNoBoundV05.lean) | [`StrictHierarchyV05`](../../lean/StrictHierarchyV05.lean) | 3 |
