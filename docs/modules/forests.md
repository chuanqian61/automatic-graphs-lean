# Forests, reversible machines and fixed local ports

Reversible computations, terminal merging, fixed source, local presentations and restricted hardness.

[All topics](../MODULES.md) · [Theorem index](../THEOREMS.md) · [Repository home](../../README.md)

This is a reading classification, not a new import hierarchy. All source paths and compile order remain unchanged. Declaration counts are from the archived kernel audit, including generated declarations.

| Module (source) | Direct project imports | Audited theorem declarations |
|---|---|---:|
| [`ForestWalk`](../../lean/ForestWalk.lean) | [`CliqueDecision`](../../lean/CliqueDecision.lean) | 24 |
| [`ForestGeometry`](../../lean/ForestGeometry.lean) | [`ForestWalk`](../../lean/ForestWalk.lean) | 57 |
| [`PortsTrace`](../../lean/PortsTrace.lean) | [`FixedBlocks`](../../lean/FixedBlocks.lean) | 27 |
| [`PortsRC`](../../lean/PortsRC.lean) | [`PortsTrace`](../../lean/PortsTrace.lean), [`GraphFiniteness`](../../lean/GraphFiniteness.lean) | 11 |
| [`PortsForest`](../../lean/PortsForest.lean) | [`ForestGeometry`](../../lean/ForestGeometry.lean), [`PortsRC`](../../lean/PortsRC.lean) | 24 |
| [`PortsFilter`](../../lean/PortsFilter.lean) | [`PortsForest`](../../lean/PortsForest.lean), [`TapePatterns`](../../lean/TapePatterns.lean) | 18 |
| [`PortsSelect`](../../lean/PortsSelect.lean) | [`PortsFilter`](../../lean/PortsFilter.lean) | 10 |
| [`PortsGeometry`](../../lean/PortsGeometry.lean) | [`PortsSelect`](../../lean/PortsSelect.lean) | 9 |
| [`PortsParameter`](../../lean/PortsParameter.lean) | [`PortsSelect`](../../lean/PortsSelect.lean) | 5 |
| [`ReversibleTape`](../../lean/ReversibleTape.lean) | [`Tape`](../../lean/Tape.lean), [`RawHistory`](../../lean/RawHistory.lean) | 37 |
| [`RawDegree`](../../lean/RawDegree.lean) | [`RealDegree`](../../lean/RealDegree.lean), [`RawParsing`](../../lean/RawParsing.lean) | 61 |
| [`RevTime`](../../lean/RevTime.lean) | [`ReversibleTape`](../../lean/ReversibleTape.lean) | 56 |
| [`RevSchur`](../../lean/RevSchur.lean) | [`Finite`](../../lean/Finite.lean) | 20 |
| [`RevCollision`](../../lean/RevCollision.lean) | [`RevTime`](../../lean/RevTime.lean), [`RevSchur`](../../lean/RevSchur.lean), [`RawDegree`](../../lean/RawDegree.lean) | 20 |
| [`PortsSource`](../../lean/PortsSource.lean) | [`FCStage`](../../lean/FCStage.lean), [`StandardSource`](../../lean/StandardSource.lean), [`DirectInput`](../../lean/DirectInput.lean), [`RevTime`](../../lean/RevTime.lean) | 24 |
| [`PortsReturn`](../../lean/PortsReturn.lean) | [`PortsSource`](../../lean/PortsSource.lean) | 15 |
| [`RawEnds`](../../lean/RawEnds.lean) | [`RawDegree`](../../lean/RawDegree.lean), [`TapePatterns`](../../lean/TapePatterns.lean) | 29 |
| [`RawGrammar`](../../lean/RawGrammar.lean) | [`RawDegree`](../../lean/RawDegree.lean), [`RawAssembly`](../../lean/RawAssembly.lean) | 24 |
| [`JTracks`](../../lean/JTracks.lean) | [`TapePatterns`](../../lean/TapePatterns.lean), [`RawGrammar`](../../lean/RawGrammar.lean) | 49 |
| [`RawStack`](../../lean/RawStack.lean) | [`FixedBlocks`](../../lean/FixedBlocks.lean) | 19 |
| [`RawLevel`](../../lean/RawLevel.lean) | [`RawEnds`](../../lean/RawEnds.lean), [`RawGrammar`](../../lean/RawGrammar.lean) | 30 |
| [`JMotion`](../../lean/JMotion.lean) | [`JTracks`](../../lean/JTracks.lean), [`RawStack`](../../lean/RawStack.lean), [`RawLevel`](../../lean/RawLevel.lean) | 36 |
| [`RawClock`](../../lean/RawClock.lean) | [`RawLevel`](../../lean/RawLevel.lean), [`FixedBlocks`](../../lean/FixedBlocks.lean) | 29 |
| [`JCol`](../../lean/JCol.lean) | [`JMotion`](../../lean/JMotion.lean), [`RawClock`](../../lean/RawClock.lean) | 16 |
| [`JCompiler`](../../lean/JCompiler.lean) | [`JCol`](../../lean/JCol.lean) | 24 |
| [`RevForest`](../../lean/RevForest.lean) | [`RevCollision`](../../lean/RevCollision.lean), [`RawReduction`](../../lean/RawReduction.lean), [`RectangleExact`](../../lean/RectangleExact.lean) | 15 |
| [`RevHalt`](../../lean/RevHalt.lean) | [`RevForest`](../../lean/RevForest.lean) | 33 |
| [`RevTests`](../../lean/RevTests.lean) | [`RevHalt`](../../lean/RevHalt.lean), [`RawGrammar`](../../lean/RawGrammar.lean), [`RawShort`](../../lean/RawShort.lean) | 31 |
| [`RevShort`](../../lean/RevShort.lean) | [`RevTests`](../../lean/RevTests.lean) | 47 |
| [`RevReg`](../../lean/RevReg.lean) | [`RevShort`](../../lean/RevShort.lean) | 10 |
| [`JReduction`](../../lean/JReduction.lean) | [`RectangleExact`](../../lean/RectangleExact.lean), [`JCompiler`](../../lean/JCompiler.lean), [`RevReg`](../../lean/RevReg.lean), [`NoPadding`](../../lean/NoPadding.lean) | 8 |
| [`MergerGeometry`](../../lean/MergerGeometry.lean) | [`RevHalt`](../../lean/RevHalt.lean), [`ForestGeometry`](../../lean/ForestGeometry.lean), [`FCFIN`](../../lean/FCFIN.lean) | 58 |
| [`PortsCells`](../../lean/PortsCells.lean) | [`PortsReturn`](../../lean/PortsReturn.lean), [`RawDegree`](../../lean/RawDegree.lean) | 20 |
| [`PortsFront`](../../lean/PortsFront.lean) | [`PortsParameter`](../../lean/PortsParameter.lean) | 49 |
| [`PortsBuild`](../../lean/PortsBuild.lean) | [`PortsCells`](../../lean/PortsCells.lean), [`PortsFront`](../../lean/PortsFront.lean), [`StandardGraphWitness`](../../lean/StandardGraphWitness.lean) | 14 |
| [`PortsReal`](../../lean/PortsReal.lean) | [`PortsBuild`](../../lean/PortsBuild.lean), [`PortsGeometry`](../../lean/PortsGeometry.lean) | 18 |
| [`RawMerge`](../../lean/RawMerge.lean) | [`RevTests`](../../lean/RevTests.lean) | 33 |
| [`JMergerReduction`](../../lean/JMergerReduction.lean) | [`JReduction`](../../lean/JReduction.lean), [`RawMerge`](../../lean/RawMerge.lean), [`MergerGeometry`](../../lean/MergerGeometry.lean) | 7 |
| [`PortsMerge`](../../lean/PortsMerge.lean) | [`PortsReal`](../../lean/PortsReal.lean) | 25 |
| [`WideBridge`](../../lean/WideBridge.lean) | [`PortsMerge`](../../lean/PortsMerge.lean), [`RevHalt`](../../lean/RevHalt.lean) | 27 |
| [`WideDecode`](../../lean/WideDecode.lean) | [`WideBridge`](../../lean/WideBridge.lean) | 27 |
| [`WideEnd`](../../lean/WideEnd.lean) | [`WideDecode`](../../lean/WideDecode.lean), [`RawGrammar`](../../lean/RawGrammar.lean) | 12 |
| [`WideScanner`](../../lean/WideScanner.lean) | [`WideEnd`](../../lean/WideEnd.lean), [`RawMerge`](../../lean/RawMerge.lean), [`JCompiler`](../../lean/JCompiler.lean) | 15 |
| [`RevPorts`](../../lean/RevPorts.lean) | [`RevReg`](../../lean/RevReg.lean) | 36 |
| [`WidePositive`](../../lean/WidePositive.lean) | [`RevPorts`](../../lean/RevPorts.lean), [`WideDecode`](../../lean/WideDecode.lean), [`JCompiler`](../../lean/JCompiler.lean) | 7 |
| [`WideNegative`](../../lean/WideNegative.lean) | [`WidePositive`](../../lean/WidePositive.lean), [`WideEnd`](../../lean/WideEnd.lean) | 12 |
| [`WideFunction`](../../lean/WideFunction.lean) | [`WideDecode`](../../lean/WideDecode.lean) | 21 |
| [`WideGeometry`](../../lean/WideGeometry.lean) | [`WideFunction`](../../lean/WideFunction.lean), [`MergerGeometry`](../../lean/MergerGeometry.lean) | 20 |
| [`WideLocal`](../../lean/WideLocal.lean) | [`WideScanner`](../../lean/WideScanner.lean), [`WideNegative`](../../lean/WideNegative.lean), [`WideGeometry`](../../lean/WideGeometry.lean) | 17 |
| [`WidePrimitive`](../../lean/WidePrimitive.lean) | [`WideGeometry`](../../lean/WideGeometry.lean), [`WideEnd`](../../lean/WideEnd.lean), [`PrimTables`](../../lean/PrimTables.lean) | 18 |
| [`WidePorts`](../../lean/WidePorts.lean) | [`WideLocal`](../../lean/WideLocal.lean), [`WidePrimitive`](../../lean/WidePrimitive.lean) | 6 |
| [`JRealized`](../../lean/JRealized.lean) | [`WireC2`](../../lean/WireC2.lean), [`JReduction`](../../lean/JReduction.lean), [`PortsCells`](../../lean/PortsCells.lean) | 16 |
| [`JLiteral`](../../lean/JLiteral.lean) | [`JRealized`](../../lean/JRealized.lean) | 7 |
| [`WideBinary`](../../lean/WideBinary.lean) | [`JLiteral`](../../lean/JLiteral.lean), [`WideNegative`](../../lean/WideNegative.lean), [`WideScanner`](../../lean/WideScanner.lean), [`WideGeometry`](../../lean/WideGeometry.lean), [`StrongC2`](../../lean/StrongC2.lean) | 19 |
| [`JLiteralGraph`](../../lean/JLiteralGraph.lean) | [`JLiteral`](../../lean/JLiteral.lean), [`StandardC2`](../../lean/StandardC2.lean) | 7 |
| [`JCat`](../../lean/JCat.lean) | [`JLiteralGraph`](../../lean/JLiteralGraph.lean), [`PrimCat`](../../lean/PrimCat.lean) | 7 |
| [`WideShape`](../../lean/WideShape.lean) | [`WideBinary`](../../lean/WideBinary.lean), [`JCat`](../../lean/JCat.lean) | 16 |
| [`WideHard`](../../lean/WideHard.lean) | [`WideShape`](../../lean/WideShape.lean), [`WidePrimitive`](../../lean/WidePrimitive.lean) | 10 |
| [`JPaint`](../../lean/JPaint.lean) | [`JCat`](../../lean/JCat.lean), [`StrongC2`](../../lean/StrongC2.lean) | 35 |
| [`JProgram`](../../lean/JProgram.lean) | [`FCPaintIndex`](../../lean/FCPaintIndex.lean), [`JCat`](../../lean/JCat.lean), [`StrongC2`](../../lean/StrongC2.lean) | 3 |
| [`JFixedProgram`](../../lean/JFixedProgram.lean) | [`JProgram`](../../lean/JProgram.lean), [`JPaint`](../../lean/JPaint.lean) | 1 |
