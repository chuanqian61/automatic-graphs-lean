# Automata, graph primitives and encodings

Finite automata, graph semantics, decision procedures, binary/number encoding and standard computation models.

[All topics](../MODULES.md) · [Theorem index](../THEOREMS.md) · [Repository home](../../README.md)

This is a reading classification, not a new import hierarchy. All source paths and compile order remain unchanged. Declaration counts are from the archived kernel audit, including generated declarations.

| Module (source) | Direct project imports | Audited theorem declarations |
|---|---|---:|
| [`Finite`](../../lean/Finite.lean) | — | 22 |
| [`Automata`](../../lean/Automata.lean) | [`Transfer`](../../lean/Transfer.lean) | 42 |
| [`Decision`](../../lean/Decision.lean) | [`Automata`](../../lean/Automata.lean), [`Finite`](../../lean/Finite.lean) | 72 |
| [`CliqueDecision`](../../lean/CliqueDecision.lean) | [`Decision`](../../lean/Decision.lean) | 47 |
| [`ColoringDecision`](../../lean/ColoringDecision.lean) | [`CliqueDecision`](../../lean/CliqueDecision.lean) | 73 |
| [`Enumeration`](../../lean/Enumeration.lean) | [`ColoringDecision`](../../lean/ColoringDecision.lean) | 29 |
| [`DFAImage`](../../lean/DFAImage.lean) | [`Enumeration`](../../lean/Enumeration.lean) | 7 |
| [`ImageEval`](../../lean/ImageEval.lean) | [`DFAImage`](../../lean/DFAImage.lean) | 2 |
| [`PrimWire`](../../lean/PrimWire.lean) | [`ImageEval`](../../lean/ImageEval.lean) | 5 |
| [`WireDFA`](../../lean/WireDFA.lean) | [`Enumeration`](../../lean/Enumeration.lean) | 13 |
| [`PrimTabulate`](../../lean/PrimTabulate.lean) | [`PrimWire`](../../lean/PrimWire.lean), [`WireDFA`](../../lean/WireDFA.lean) | 6 |
| [`FixedBlocks`](../../lean/FixedBlocks.lean) | [`Automata`](../../lean/Automata.lean), [`Finite`](../../lean/Finite.lean) | 55 |
| [`PrimDFA`](../../lean/PrimDFA.lean) | [`PrimTabulate`](../../lean/PrimTabulate.lean), [`FixedBlocks`](../../lean/FixedBlocks.lean) | 36 |
| [`ShiftRaw`](../../lean/ShiftRaw.lean) | [`Automata`](../../lean/Automata.lean) | 116 |
| [`NoPadding`](../../lean/NoPadding.lean) | [`FixedBlocks`](../../lean/FixedBlocks.lean), [`ShiftRaw`](../../lean/ShiftRaw.lean), [`CliqueDecision`](../../lean/CliqueDecision.lean) | 9 |
| [`PrimTables`](../../lean/PrimTables.lean) | [`PrimDFA`](../../lean/PrimDFA.lean), [`NoPadding`](../../lean/NoPadding.lean) | 0 |
| [`PrimLane`](../../lean/PrimLane.lean) | [`PrimTables`](../../lean/PrimTables.lean), [`RawWord`](../../lean/RawWord.lean) | 38 |
| [`PrimFixed`](../../lean/PrimFixed.lean) | [`PrimTables`](../../lean/PrimTables.lean), [`NoPadding`](../../lean/NoPadding.lean) | 24 |
| [`PrimPad`](../../lean/PrimPad.lean) | [`PrimTables`](../../lean/PrimTables.lean) | 6 |
| [`PrimImageFamily`](../../lean/PrimImageFamily.lean) | [`PrimTables`](../../lean/PrimTables.lean) | 6 |
| [`OrdinaryColor`](../../lean/OrdinaryColor.lean) | [`Enumeration`](../../lean/Enumeration.lean) | 33 |
| [`Tape`](../../lean/Tape.lean) | [`Frames`](../../lean/Frames.lean), [`Collision`](../../lean/Collision.lean) | 41 |
| [`TapePatterns`](../../lean/TapePatterns.lean) | [`FixedBlocks`](../../lean/FixedBlocks.lean), [`CliqueDecision`](../../lean/CliqueDecision.lean), [`Tape`](../../lean/Tape.lean), [`RawAssembly`](../../lean/RawAssembly.lean) | 119 |
| [`PredDFA`](../../lean/PredDFA.lean) | [`TapePatterns`](../../lean/TapePatterns.lean), [`ColoringDecision`](../../lean/ColoringDecision.lean) | 17 |
| [`SerializedReductions`](../../lean/SerializedReductions.lean) | [`DFAImage`](../../lean/DFAImage.lean), [`ScopeEnd`](../../lean/ScopeEnd.lean), [`BC73Public`](../../lean/BC73Public.lean) | 28 |
| [`NatCodec`](../../lean/NatCodec.lean) | [`SerializedReductions`](../../lean/SerializedReductions.lean) | 53 |
| [`PrimCodec`](../../lean/PrimCodec.lean) | [`NatCodec`](../../lean/NatCodec.lean) | 13 |
| [`PrimParse`](../../lean/PrimParse.lean) | [`PrimCodec`](../../lean/PrimCodec.lean) | 16 |
| [`PrimSerialize`](../../lean/PrimSerialize.lean) | [`PrimParse`](../../lean/PrimParse.lean) | 10 |
| [`PrimLiteral`](../../lean/PrimLiteral.lean) | [`PrimWire`](../../lean/PrimWire.lean) | 24 |
| [`FoldedTape`](../../lean/FoldedTape.lean) | [`Tape`](../../lean/Tape.lean) | 108 |
| [`DirectInput`](../../lean/DirectInput.lean) | [`FoldedTape`](../../lean/FoldedTape.lean) | 5 |
| [`WireSeed`](../../lean/WireSeed.lean) | [`SeededReductions`](../../lean/SeededReductions.lean) | 8 |
| [`StandardHalting`](../../lean/StandardHalting.lean) | — | 13 |
| [`StandardTM0`](../../lean/StandardTM0.lean) | [`StandardHalting`](../../lean/StandardHalting.lean) | 10 |
| [`StandardInputWord`](../../lean/StandardInputWord.lean) | [`StandardTM0`](../../lean/StandardTM0.lean) | 32 |
| [`RelativeTapeBridge`](../../lean/RelativeTapeBridge.lean) | [`FoldedTape`](../../lean/FoldedTape.lean) | 24 |
| [`RestrictedSource`](../../lean/RestrictedSource.lean) | [`FoldedTape`](../../lean/FoldedTape.lean) | 8 |
| [`StandardSource`](../../lean/StandardSource.lean) | [`StandardTM0`](../../lean/StandardTM0.lean), [`RelativeTapeBridge`](../../lean/RelativeTapeBridge.lean), [`RestrictedSource`](../../lean/RestrictedSource.lean) | 22 |
| [`NativeInput`](../../lean/NativeInput.lean) | [`NatCodec`](../../lean/NatCodec.lean), [`FoldedTape`](../../lean/FoldedTape.lean) | 7 |
| [`StandardGraphWitness`](../../lean/StandardGraphWitness.lean) | [`StandardSource`](../../lean/StandardSource.lean), [`NativeInput`](../../lean/NativeInput.lean) | 2 |
| [`WireInput`](../../lean/WireInput.lean) | [`StandardInputWord`](../../lean/StandardInputWord.lean), [`StandardGraphWitness`](../../lean/StandardGraphWitness.lean), [`DirectInput`](../../lean/DirectInput.lean), [`SeededReductions`](../../lean/SeededReductions.lean), [`ClassificationAssembly`](../../lean/ClassificationAssembly.lean) | 4 |
| [`PrimConvolution`](../../lean/PrimConvolution.lean) | [`PrimWire`](../../lean/PrimWire.lean), [`SerializedReductions`](../../lean/SerializedReductions.lean) | 11 |
| [`PrimListOps`](../../lean/PrimListOps.lean) | — | 3 |
| [`PrimRowWidth`](../../lean/PrimRowWidth.lean) | [`RawOverlap`](../../lean/RawOverlap.lean), [`PrimLiteral`](../../lean/PrimLiteral.lean) | 52 |
| [`PrimFeed`](../../lean/PrimFeed.lean) | [`PrimFixed`](../../lean/PrimFixed.lean) | 10 |
| [`FlatEmpty`](../../lean/FlatEmpty.lean) | [`ImageEval`](../../lean/ImageEval.lean), [`Decision`](../../lean/Decision.lean) | 29 |
| [`PrimCat`](../../lean/PrimCat.lean) | [`PrimDFA`](../../lean/PrimDFA.lean), [`PrimListOps`](../../lean/PrimListOps.lean), [`RawAssembly`](../../lean/RawAssembly.lean) | 9 |
