# Ordinary finite coloring and chromatic profiles

FIN reduction, parity product, acceptance switches, palettes, fixed environments and restricted classes.

[All topics](../MODULES.md) · [Theorem index](../THEOREMS.md) · [Repository home](../../README.md)

This is a reading classification, not a new import hierarchy. All source paths and compile order remain unchanged. Declaration counts are from the archived kernel audit, including generated declarations.

| Module (source) | Direct project imports | Audited theorem declarations |
|---|---|---:|
| [`FCFIN`](../../lean/FCFIN.lean) | [`StandardHalting`](../../lean/StandardHalting.lean), [`ClassificationAssembly`](../../lean/ClassificationAssembly.lean) | 27 |
| [`FCRawSwitch`](../../lean/FCRawSwitch.lean) | [`DFAImage`](../../lean/DFAImage.lean), [`TapePatterns`](../../lean/TapePatterns.lean), [`NoPadding`](../../lean/NoPadding.lean), [`RawPair`](../../lean/RawPair.lean) | 52 |
| [`FCSegments`](../../lean/FCSegments.lean) | [`FCRawSwitch`](../../lean/FCRawSwitch.lean) | 25 |
| [`FCWidth`](../../lean/FCWidth.lean) | [`Tape`](../../lean/Tape.lean) | 16 |
| [`ExactPalette`](../../lean/ExactPalette.lean) | — | 6 |
| [`FCShift`](../../lean/FCShift.lean) | — | 15 |
| [`FCLower`](../../lean/FCLower.lean) | [`ExactPalette`](../../lean/ExactPalette.lean), [`FCShift`](../../lean/FCShift.lean) | 3 |
| [`FCLayer`](../../lean/FCLayer.lean) | [`ExactPalette`](../../lean/ExactPalette.lean) | 10 |
| [`FCExact`](../../lean/FCExact.lean) | [`FCLower`](../../lean/FCLower.lean), [`FCLayer`](../../lean/FCLayer.lean) | 22 |
| [`FCSwitch`](../../lean/FCSwitch.lean) | [`FCExact`](../../lean/FCExact.lean) | 37 |
| [`FCGirth`](../../lean/FCGirth.lean) | [`FCExact`](../../lean/FCExact.lean) | 20 |
| [`FCWheel`](../../lean/FCWheel.lean) | [`FCGirth`](../../lean/FCGirth.lean) | 23 |
| [`FCCompiledSwitch`](../../lean/FCCompiledSwitch.lean) | [`FCSwitch`](../../lean/FCSwitch.lean), [`FCWheel`](../../lean/FCWheel.lean) | 29 |
| [`FCSwitchBridge`](../../lean/FCSwitchBridge.lean) | [`FCRawSwitch`](../../lean/FCRawSwitch.lean), [`FCCompiledSwitch`](../../lean/FCCompiledSwitch.lean) | 32 |
| [`FCTapeAdapter`](../../lean/FCTapeAdapter.lean) | [`FCWidth`](../../lean/FCWidth.lean), [`FCSwitchBridge`](../../lean/FCSwitchBridge.lean) | 33 |
| [`FCStage`](../../lean/FCStage.lean) | [`StandardInputWord`](../../lean/StandardInputWord.lean), [`StandardTM0`](../../lean/StandardTM0.lean), [`FCExact`](../../lean/FCExact.lean) | 25 |
| [`FCSemanticSource`](../../lean/FCSemanticSource.lean) | [`FCFIN`](../../lean/FCFIN.lean), [`FCStage`](../../lean/FCStage.lean), [`FCCompiledSwitch`](../../lean/FCCompiledSwitch.lean) | 9 |
| [`FCBounded`](../../lean/FCBounded.lean) | [`FCCompiledSwitch`](../../lean/FCCompiledSwitch.lean), [`FCWidth`](../../lean/FCWidth.lean) | 20 |
| [`FCAssemble`](../../lean/FCAssemble.lean) | [`FCSemanticSource`](../../lean/FCSemanticSource.lean), [`FCBounded`](../../lean/FCBounded.lean), [`StandardSource`](../../lean/StandardSource.lean), [`DirectInput`](../../lean/DirectInput.lean) | 21 |
| [`FCKey`](../../lean/FCKey.lean) | [`FCTapeAdapter`](../../lean/FCTapeAdapter.lean), [`FCAssemble`](../../lean/FCAssemble.lean), [`RawAssembly`](../../lean/RawAssembly.lean) | 76 |
| [`FCKeyHits`](../../lean/FCKeyHits.lean) | [`FCKey`](../../lean/FCKey.lean) | 3 |
| [`FCRunLift`](../../lean/FCRunLift.lean) | [`FCKeyHits`](../../lean/FCKeyHits.lean) | 19 |
| [`FCRealSource`](../../lean/FCRealSource.lean) | [`FCRunLift`](../../lean/FCRunLift.lean), [`StandardGraphWitness`](../../lean/StandardGraphWitness.lean) | 11 |
| [`FCGuard`](../../lean/FCGuard.lean) | [`FCSegments`](../../lean/FCSegments.lean), [`PrimLiteral`](../../lean/PrimLiteral.lean), [`PrimDFA`](../../lean/PrimDFA.lean), [`FCRealSource`](../../lean/FCRealSource.lean) | 18 |
| [`FCSlotDFA`](../../lean/FCSlotDFA.lean) | [`FCSegments`](../../lean/FCSegments.lean) | 39 |
| [`FCWordDFA`](../../lean/FCWordDFA.lean) | [`FCSlotDFA`](../../lean/FCSlotDFA.lean) | 26 |
| [`FCFilter`](../../lean/FCFilter.lean) | [`FCGuard`](../../lean/FCGuard.lean), [`FCWordDFA`](../../lean/FCWordDFA.lean) | 32 |
| [`FCBinary`](../../lean/FCBinary.lean) | [`PrimFixed`](../../lean/PrimFixed.lean), [`PrimSerialize`](../../lean/PrimSerialize.lean) | 10 |
| [`FCUniversal`](../../lean/FCUniversal.lean) | [`FCFilter`](../../lean/FCFilter.lean), [`FCBinary`](../../lean/FCBinary.lean) | 15 |
| [`FCMark`](../../lean/FCMark.lean) | [`FCWordDFA`](../../lean/FCWordDFA.lean), [`FCSwitchBridge`](../../lean/FCSwitchBridge.lean) | 25 |
| [`FCDisplay`](../../lean/FCDisplay.lean) | [`FCMark`](../../lean/FCMark.lean), [`FCTapeAdapter`](../../lean/FCTapeAdapter.lean) | 20 |
| [`FCUniversalLift`](../../lean/FCUniversalLift.lean) | [`FCDisplay`](../../lean/FCDisplay.lean), [`FCBinary`](../../lean/FCBinary.lean) | 13 |
| [`FCComplete`](../../lean/FCComplete.lean) | [`FCUniversal`](../../lean/FCUniversal.lean), [`FCUniversalLift`](../../lean/FCUniversalLift.lean), [`PrimFiniteColorFinal`](../../lean/PrimFiniteColorFinal.lean) | 17 |
| [`FCGuardAudit`](../../lean/FCGuardAudit.lean) | [`FCUniversalLift`](../../lean/FCUniversalLift.lean), [`FCUniversal`](../../lean/FCUniversal.lean) | 8 |
| [`FCRawIso`](../../lean/FCRawIso.lean) | [`FCDisplay`](../../lean/FCDisplay.lean) | 12 |
| [`FCAmbient`](../../lean/FCAmbient.lean) | [`FCGuardAudit`](../../lean/FCGuardAudit.lean), [`FCRawIso`](../../lean/FCRawIso.lean) | 15 |
| [`FCComponents`](../../lean/FCComponents.lean) | [`FCAmbient`](../../lean/FCAmbient.lean) | 20 |
| [`FCFiberReduction`](../../lean/FCFiberReduction.lean) | [`FCComponents`](../../lean/FCComponents.lean), [`FCComplete`](../../lean/FCComplete.lean) | 2 |
| [`FCRealize`](../../lean/FCRealize.lean) | [`FCFiberReduction`](../../lean/FCFiberReduction.lean) | 6 |
| [`FCNormalForm`](../../lean/FCNormalForm.lean) | [`FCRealize`](../../lean/FCRealize.lean) | 11 |
| [`FCUniversalProfile`](../../lean/FCUniversalProfile.lean) | [`FCNormalForm`](../../lean/FCNormalForm.lean) | 5 |
| [`FCOneOne`](../../lean/FCOneOne.lean) | [`FCFiberReduction`](../../lean/FCFiberReduction.lean) | 2 |
| [`FCNormalize`](../../lean/FCNormalize.lean) | [`FCComplete`](../../lean/FCComplete.lean), [`PrimImageFamily`](../../lean/PrimImageFamily.lean), [`PrimPad`](../../lean/PrimPad.lean) | 12 |
| [`FCStrong`](../../lean/FCStrong.lean) | [`FCNormalize`](../../lean/FCNormalize.lean) | 6 |
| [`FCFixedOrdinary`](../../lean/FCFixedOrdinary.lean) | [`FCRealize`](../../lean/FCRealize.lean) | 18 |
| [`FCPaint`](../../lean/FCPaint.lean) | [`FCFixedOrdinary`](../../lean/FCFixedOrdinary.lean) | 10 |
| [`FCArcBase`](../../lean/FCArcBase.lean) | [`FCTapeAdapter`](../../lean/FCTapeAdapter.lean), [`ScopeEnd`](../../lean/ScopeEnd.lean), [`RectangleExact`](../../lean/RectangleExact.lean), [`PrimLiteral`](../../lean/PrimLiteral.lean) | 23 |
| [`FCArcColors`](../../lean/FCArcColors.lean) | [`FCArcBase`](../../lean/FCArcBase.lean) | 14 |
| [`FCArcFraction`](../../lean/FCArcFraction.lean) | [`FCArcColors`](../../lean/FCArcColors.lean) | 6 |
| [`FCArcNumber`](../../lean/FCArcNumber.lean) | [`FCArcFraction`](../../lean/FCArcFraction.lean), [`FCStrong`](../../lean/FCStrong.lean) | 20 |
| [`FCArcSharp`](../../lean/FCArcSharp.lean) | [`FCArcNumber`](../../lean/FCArcNumber.lean), [`FCNormalForm`](../../lean/FCNormalForm.lean) | 20 |
| [`FCWild`](../../lean/FCWild.lean) | [`FCComplete`](../../lean/FCComplete.lean), [`FCAmbient`](../../lean/FCAmbient.lean) | 8 |
| [`FCUniversalWild`](../../lean/FCUniversalWild.lean) | [`FCWild`](../../lean/FCWild.lean), [`FCUniversalProfile`](../../lean/FCUniversalProfile.lean) | 5 |
| [`FCRestriction`](../../lean/FCRestriction.lean) | [`FCFixedOrdinary`](../../lean/FCFixedOrdinary.lean), [`StandardBCL`](../../lean/StandardBCL.lean) | 22 |
| [`FCRestrictedClass`](../../lean/FCRestrictedClass.lean) | [`FCRestriction`](../../lean/FCRestriction.lean) | 20 |
| [`FCPaintIndex`](../../lean/FCPaintIndex.lean) | [`FCPaint`](../../lean/FCPaint.lean) | 7 |
| [`FCProductAudit`](../../lean/FCProductAudit.lean) | [`FCComplete`](../../lean/FCComplete.lean) | 9 |
