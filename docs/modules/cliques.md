# Clique boundedness and aligned slots

Aligned-slot layout, walk extraction, clique realization, rank and compressed witnesses.

[All topics](../MODULES.md) · [Theorem index](../THEOREMS.md) · [Repository home](../../README.md)

This is a reading classification, not a new import hierarchy. All source paths and compile order remain unchanged. Declaration counts are from the archived kernel audit, including generated declarations.

| Module (source) | Direct project imports | Audited theorem declarations |
|---|---|---:|
| [`Slots`](../../lean/Slots.lean) | — | 69 |
| [`Rank`](../../lean/Rank.lean) | [`Slots`](../../lean/Slots.lean), [`Finite`](../../lean/Finite.lean) | 21 |
| [`Transfer`](../../lean/Transfer.lean) | [`Rank`](../../lean/Rank.lean), [`History`](../../lean/History.lean) | 39 |
| [`Frames`](../../lean/Frames.lean) | [`Transfer`](../../lean/Transfer.lean) | 32 |
| [`RawWord`](../../lean/RawWord.lean) | [`Frames`](../../lean/Frames.lean), [`Automata`](../../lean/Automata.lean) | 98 |
| [`VertexLayout`](../../lean/VertexLayout.lean) | [`RawWord`](../../lean/RawWord.lean) | 40 |
| [`RawPair`](../../lean/RawPair.lean) | [`RawWord`](../../lean/RawWord.lean) | 59 |
| [`Interval`](../../lean/Interval.lean) | [`RawPair`](../../lean/RawPair.lean) | 92 |
| [`LayoutRows`](../../lean/LayoutRows.lean) | [`VertexLayout`](../../lean/VertexLayout.lean), [`Interval`](../../lean/Interval.lean) | 81 |
| [`Track`](../../lean/Track.lean) | [`LayoutRows`](../../lean/LayoutRows.lean) | 39 |
| [`Faithful`](../../lean/Faithful.lean) | [`Track`](../../lean/Track.lean) | 74 |
| [`RawGraph`](../../lean/RawGraph.lean) | [`Faithful`](../../lean/Faithful.lean) | 28 |
| [`BC73Tape`](../../lean/BC73Tape.lean) | [`RawGraph`](../../lean/RawGraph.lean), [`TapePatterns`](../../lean/TapePatterns.lean) | 16 |
| [`BC73Colors`](../../lean/BC73Colors.lean) | [`BC73Tape`](../../lean/BC73Tape.lean), [`Enumeration`](../../lean/Enumeration.lean) | 14 |
| [`BC73Public`](../../lean/BC73Public.lean) | [`BC73Colors`](../../lean/BC73Colors.lean), [`NoPadding`](../../lean/NoPadding.lean), [`GraphFiniteness`](../../lean/GraphFiniteness.lean) | 7 |
| [`PrimBC73`](../../lean/PrimBC73.lean) | [`PrimLane`](../../lean/PrimLane.lean), [`PrimFixed`](../../lean/PrimFixed.lean), [`PrimPad`](../../lean/PrimPad.lean), [`PrimImageFamily`](../../lean/PrimImageFamily.lean), [`PrimSerialize`](../../lean/PrimSerialize.lean), [`PrimLiteral`](../../lean/PrimLiteral.lean), [`WireSeed`](../../lean/WireSeed.lean) | 6 |
| [`WirePromise`](../../lean/WirePromise.lean) | [`PrimBC73`](../../lean/PrimBC73.lean), [`WireInput`](../../lean/WireInput.lean) | 3 |
| [`StandardBC73`](../../lean/StandardBC73.lean) | [`WirePromise`](../../lean/WirePromise.lean) | 9 |
| [`FibSlots`](../../lean/FibSlots.lean) | [`Slots`](../../lean/Slots.lean) | 71 |
| [`FibRaw`](../../lean/FibRaw.lean) | [`FibSlots`](../../lean/FibSlots.lean), [`RawGraph`](../../lean/RawGraph.lean) | 5 |
