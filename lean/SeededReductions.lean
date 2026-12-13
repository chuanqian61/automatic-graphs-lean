import ScopeEnd
import BC73Public
import DFAImage
import DirectInput

namespace SeededReductions
open Machines FixedBlocks
open BC73Raw

def haltsAt (m : Tape.Machine Q G) (s : Tape.Config Q G) : Prop :=
  ∃ n, Frames.run (Tape.next m) s n = none

-- BC73 depends on the seed only through this literal-word recognizer.
def seedDFA (q : Table Q) (g : Table G) (s : Tape.Config Q G) :=
  TapePatterns.wordDFA (TapePatterns.symbolAlphabet q g) (Tape.encode s)

theorem seed_pred (q : Table Q) (g : Table G) (s : Tape.Config Q G) (w : List (TapePatterns.Symbol Q G)) :
    srcI (TapePatterns.configDFA q g) (seedDFA q g s) w ↔ w = Tape.encode s := by
  unfold srcI seedDFA
  rw [TapePatterns.exactWord,TapePatterns.configuration_word]
  exact ⟨And.right,fun h => ⟨⟨_,h⟩,h⟩⟩

theorem seedWalk (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) (n : Nat) :
    Slots.Walk (srcI (TapePatterns.configDFA q g) (seedDFA q g s))
      (srcR (TapePatterns.configDFA q g) (TapePatterns.stepDFA q g m)) n ↔
    Slots.Walk (· = s) (Frames.step (Tape.next m)) n := by
  constructor
  · rintro ⟨f,hi,hs⟩
    refine ⟨decodeTape m ∘ f,?_,?_⟩
    · change decodeTape m (f 0) = _
      rw [(seed_pred ..).mp hi, decode_tape_enc]
    · intro j hj
      obtain ⟨x,y,hx,hy,he⟩ := (tape_step_pred ..).mp (hs j hj)
      change Tape.next m (decodeTape m (f j)) = some (decodeTape m (f (j+1)))
      rwa [hx,hy,decode_tape_enc,decode_tape_enc]
  · rintro ⟨f,hi,hs⟩
    refine ⟨Tape.encode ∘ f,(seed_pred ..).mpr (congrArg Tape.encode hi),?_⟩
    intro j hj
    exact (tape_step_pred ..).mpr ⟨f j,f (j+1),rfl,rfl,hs j hj⟩

def cliqueVertex (q : Table Q) (g : Table G) (s : Tape.Config Q G) : DFA Bool :=
  binaryD (letterAlphabet (TapePatterns.symbolAlphabet q g)) (lane (TapePatterns.configDFA q g) (seedDFA q g s))

def cliqueBare (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) : DFA (Bool × Bool) :=
  binaryE (letterAlphabet (TapePatterns.symbolAlphabet q g))
    (symmetrize (TapePatterns.configDFA q g) (seedDFA q g s) (TapePatterns.stepDFA q g m))

def cliqueEdge (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :=
  NoPadding.rejectPads (cliqueBare q g m s)

theorem bcl_seed (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    boundedCliques (cliqueVertex q g s) (cliqueEdge q g m s) ↔ haltsAt m s := by
  have hl : ∀ w, acc (cliqueVertex q g s) w → ¬acc (cliqueEdge q g m s) (zipPad w w) := by
    intro w hw h
    obtain ⟨y,_,rfl⟩ := (binary_vertex_image ..).mp hw
    exact raw_no_loop _ _ _ _ ((compiled_same_length_edge ..).mp ((NoPadding.padded_accept ..).mp h))
  have hpair (n : Nat) : (∃ ws : Fin n → List Bool,tupleClique (cliqueVertex q g s) (cliqueEdge q g m s) ws) ↔
      BinaryClique (letterAlphabet (TapePatterns.symbolAlphabet q g)) (TapePatterns.configDFA q g)
        (seedDFA q g s) (TapePatterns.stepDFA q g m) n := by
    have hh := (pairs_as_tuple (cliqueVertex q g s) (cliqueEdge q g m s) hl n).symm
    simpa only [cliqueEdge,NoPadding.padded_accept,BinaryClique,cliqueVertex,cliqueBare,sameLengthEdge]
      using hh
  unfold boundedCliques
  simp only [hpair,cliques_binary]
  change RawBounded (TapePatterns.configDFA q g) (seedDFA q g s) (TapePatterns.stepDFA q g m) ↔ _
  rw [bc73_raw_bounded,haltsAt]
  refine exists_congr (fun n => ?_)
  rw [seedWalk q g m s n, Transfer.trace_iff, Frames.operational]
  exact ⟨Classical.byContradiction,fun h hn => hn h⟩

theorem fc_seed (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    finiteColor (cliqueVertex q g s) (cliqueEdge q g m s) ↔ haltsAt m s := by
  constructor
  · exact fun h => (bcl_seed q g m s).mp (finite_mono_bound _ _ h)
  · rintro ⟨n,hn⟩
    have hf : RegularFamily (cliqueVertex q g s) (cliqueBare q g m s) n := by
      apply (binary_regular_family ..).mpr
      apply no_walk_regular _ _ _ (letterAlphabet (TapePatterns.symbolAlphabet q g))
      intro h
      exact ((Frames.operational _ _ _).mp ((Transfer.trace_iff _ _ _).mp ((seedWalk q g m s n).mp h))) hn
    obtain ⟨f,hf⟩ := palette_from_family _ _ _ hf
    exact ⟨n,f,fun x y hx hy he => hf x y hx hy ((NoPadding.padded_accept ..).mp he)⟩

open History RawReduction RawAssembly RawParsing RawHistory RawScanners RawOverlap RawShort RawPositive

def coloredAlphabet (q : Table Q) (g : Table G) (s : Tape.Config Q G) :=
  rowAlphabet (TapePatterns.symbolAlphabet q g) (Tape.width s)

def colorVertex (q : Table Q) (g : Table G) (s : Tape.Config Q G) : DFA Bool :=
  binaryD (coloredAlphabet q g s) (allVertices (Tape.width s))

def colorBare (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) : DFA (Bool × Bool) :=
  let _ := (TapePatterns.symbolAlphabet q g).eq
  binaryE (coloredAlphabet q g s) (symCompiler (Tape.width s) (Tape.encode s) (TapePatterns.stepDFA q g m))

def colorEdge (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :=
  NoPadding.rejectPads (colorBare q g m s)

theorem seedTerminates (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    haltsAt m s ↔ ∃ t, TerminalAt (Frames.step (Tape.next m)) s t := by
  constructor
  · rintro ⟨n,hn⟩
    exact ofGap (fun h => (Frames.operational _ _ _).mp h hn)
  · rintro ⟨t,ht⟩
    exact ⟨t+1,Classical.byContradiction (fun h =>
      (noMore (Frames.functional _) ht).2 ((Frames.operational _ _ _).mpr h))⟩

theorem rc_seed (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    regularColor (colorVertex q g s) (colorEdge q g m s) ↔ haltsAt m s := by
  rw [colorEdge,← ScopeEnd.family_iff,seedTerminates]
  constructor
  · rintro ⟨k,h⟩
    apply Classical.byContradiction
    intro hn
    unfold colorVertex colorBare at h
    rw [binary_regular_family] at h
    let _ := (TapePatterns.symbolAlphabet q g).eq
    have grow (x y) (h : tapeSource q g m x y) : y.length ≤ x.length+(Tape.width s) := by
      have hh := source_growth q g m x y h
      unfold Tape.width
      omega
    refine negative_regular (s := Tape.encode s) (b := (Tape.width s)) (TapePatterns.stepDFA q g m)
      ?_ (by simp only [Tape.len, Nat.le_refl]) grow k h
    rintro ⟨t,ht⟩
    exact hn ⟨t,(terminating_iff q g m s t).mp ht⟩
  · rintro ⟨t,ht⟩
    refine ⟨2,?_⟩
    unfold colorVertex colorBare
    rw [binary_regular_family]
    let _ := (TapePatterns.symbolAlphabet q g).eq
    exact positive_regular _ (source_functional q g m)
      (terminalDFA (TapePatterns.symbolAlphabet q g) (TapePatterns.stepDFA q g m))
      (terminalDFA_correct _ _) t ((terminating_iff q g m s t).mpr ht)

def seedOrdinary (q : Table Q) (g : Table G) (s : Tape.Config Q G) : List Bool → Nat :=
  transportColor (coloredAlphabet q g s) (ordinaryColor (Tape.width s)) 0

theorem seedOrdinary_two (q : Table Q) (g : Table G) (s : Tape.Config Q G) (w : List Bool) :
    seedOrdinary q g s w < 2 := by
  unfold seedOrdinary transportColor
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

def seedTwoColor (q : Table Q) (g : Table G) (s : Tape.Config Q G) (w : List Bool) : Fin 2 :=
  ⟨seedOrdinary q g s w,seedOrdinary_two q g s w⟩

theorem rc_seed_promised (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    properColor (colorVertex q g s) (colorEdge q g m s) (seedTwoColor q g s) := by
  intro x y hx hy he hn
  have h := congrArg Fin.val hn
  change seedOrdinary q g s x = seedOrdinary q g s y at h
  let _ := (TapePatterns.symbolAlphabet q g).eq
  have hp : ∀ x y, acc (allVertices (Tape.width s)) x → acc (allVertices (Tape.width s)) y →
      sameLengthEdge (symCompiler (Tape.width s) (Tape.encode s) (TapePatterns.stepDFA q g m)) x y →
      ordinaryColor (Tape.width s) x ≠ ordinaryColor (Tape.width s) y := by
    intro x y _ _ hx
    exact color_compiled (TapePatterns.stepDFA q g m) hx
  exact (transportColor_correct _ _ _ _ _ hp) x y hx hy ((NoPadding.padded_accept ..).mp he) h

#print axioms bcl_seed
#print axioms fc_seed
#print axioms rc_seed
#print axioms rc_seed_promised
end SeededReductions
