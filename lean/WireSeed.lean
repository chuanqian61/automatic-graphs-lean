import SeededReductions
namespace SeededReductions
open Machines FixedBlocks BC73Raw

theorem fromSeedWalk (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (s : Tape.Config Q G) (i : DFA (TapePatterns.Symbol Q G)) (hi : ∀ w, acc i w ↔ w=Tape.encode s)
    (n : Nat) :
    Slots.Walk (srcI (TapePatterns.configDFA q g) i)
      (srcR (TapePatterns.configDFA q g) (TapePatterns.stepDFA q g m)) n ↔
    Slots.Walk (· = s) (Frames.step (Tape.next m)) n := by
  rw [← seedWalk q g m s n]
  have h : srcI (TapePatterns.configDFA q g) i = srcI (TapePatterns.configDFA q g) (seedDFA q g s) := by
    funext w
    unfold srcI seedDFA
    rw [hi,TapePatterns.exactWord]
  rw [h]

def cliqueVertexFrom (q : Table Q) (g : Table G) (i : DFA (TapePatterns.Symbol Q G)) : DFA Bool :=
  binaryD (letterAlphabet (TapePatterns.symbolAlphabet q g)) (lane (TapePatterns.configDFA q g) i)

def cliqueBareFrom (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (i : DFA (TapePatterns.Symbol Q G)) : DFA (Bool × Bool) :=
  binaryE (letterAlphabet (TapePatterns.symbolAlphabet q g))
    (symmetrize (TapePatterns.configDFA q g) i (TapePatterns.stepDFA q g m))

def cliqueEdgeFrom (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (i : DFA (TapePatterns.Symbol Q G)) :=
  NoPadding.rejectPads (cliqueBareFrom q g m i)

theorem bcl_from_exact (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) (i : DFA (TapePatterns.Symbol Q G)) (hi : ∀ w, acc i w ↔ w=Tape.encode s) :
    boundedCliques (cliqueVertexFrom q g i) (cliqueEdgeFrom q g m i) ↔ haltsAt m s := by
  have hl : ∀ w, acc (cliqueVertexFrom q g i) w → ¬acc (cliqueEdgeFrom q g m i) (zipPad w w) := by
    intro w hw h
    obtain ⟨y,_,rfl⟩ := (binary_vertex_image ..).mp hw
    exact raw_no_loop _ _ _ _ ((compiled_same_length_edge ..).mp ((NoPadding.padded_accept ..).mp h))
  have hpair (n : Nat) : (∃ ws : Fin n → List Bool,tupleClique (cliqueVertexFrom q g i) (cliqueEdgeFrom q g m i) ws) ↔
      BinaryClique (letterAlphabet (TapePatterns.symbolAlphabet q g)) (TapePatterns.configDFA q g)
        i (TapePatterns.stepDFA q g m) n := by
    have hh := (pairs_as_tuple (cliqueVertexFrom q g i) (cliqueEdgeFrom q g m i) hl n).symm
    simpa only [cliqueEdgeFrom,NoPadding.padded_accept,BinaryClique,cliqueVertexFrom,cliqueBareFrom,sameLengthEdge]
      using hh
  unfold boundedCliques
  simp only [hpair,cliques_binary]
  change RawBounded (TapePatterns.configDFA q g) i (TapePatterns.stepDFA q g m) ↔ _
  rw [bc73_raw_bounded,haltsAt]
  refine exists_congr (fun n => ?_)
  rw [fromSeedWalk q g m s i hi n, Transfer.trace_iff, Frames.operational]
  exact ⟨Classical.byContradiction,fun h hn => hn h⟩

theorem fc_from_exact (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) (i : DFA (TapePatterns.Symbol Q G)) (hi : ∀ w, acc i w ↔ w=Tape.encode s) :
    finiteColor (cliqueVertexFrom q g i) (cliqueEdgeFrom q g m i) ↔ haltsAt m s := by
  constructor
  · exact fun h => (bcl_from_exact q g m s i hi).mp (finite_mono_bound _ _ h)
  · rintro ⟨n,hn⟩
    have hf : RegularFamily (cliqueVertexFrom q g i) (cliqueBareFrom q g m i) n := by
      apply (binary_regular_family ..).mpr
      apply no_walk_regular _ _ _ (letterAlphabet (TapePatterns.symbolAlphabet q g))
      intro h
      exact ((Frames.operational _ _ _).mp ((Transfer.trace_iff _ _ _).mp ((fromSeedWalk q g m s i hi n).mp h))) hn
    obtain ⟨f,hf⟩ := palette_from_family _ _ _ hf
    exact ⟨n,f,fun x y hx hy he => hf x y hx hy ((NoPadding.padded_accept ..).mp he)⟩

end SeededReductions
