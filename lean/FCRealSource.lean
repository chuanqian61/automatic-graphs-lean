import FCRunLift
import StandardGraphWitness
namespace FCKey
open Tape FCWidth FCSwitch FCTapeAdapter A07Standard FCStage Machines
variable {Q : Type} (r : ℕ) (hr : 0 < r) (q : Table Q) (g : Table TapeAlphabet)
  (S : FoldedTape.Source Q TapeAlphabet) (e : ℕ)
abbrev Q' (Q : Type) (r : ℕ) := Stage r × FoldedTape.State Q
abbrev Cell' := FoldedTape.Cell TapeAlphabet
abbrev Entry (Q : Type) (r : ℕ) := Setup TapeAlphabet (Q' Q r) Cell'

def make (hr : 0 < r) : Entry Q r where
  a := g
  q := Machines.prod (finTable (r+1)) (TapePatterns.alphabetSum
    ⟨[()],by intro x; cases x; simp,inferInstance⟩ (Machines.prod q boolTable))
  g := NativeInput.finiteCell g
  m := lifted r (FoldedTape.folded S) (.inr (S.start,false))
  s := (numericInput e).tail.map FCStage.decode
  h := ⟨FCStage.decode 2,S.blank,true⟩
  bit := ⟨FCStage.decode 1,S.blank,false⟩
  sep := ⟨FCStage.decode 3,S.blank,false⟩
  read a := ⟨a,S.blank,false⟩
  live := by simp [lifted,stage,hr]

theorem base_exact (n : ℕ) : base (make r q g S e hr) n =
    wrap r (stage r 0 (Nat.zero_le _)) (FoldedTape.directInput S ((raw e n).map FCStage.decode)) := by
  simp [make,base,wrap,lifted,FoldedTape.directInput,raw,List.map_replicate,List.map_map,
    Function.comp_def]

theorem threshold
    (hs : ∀ a n, (∃ k, Frames.run (FoldedTape.idealStep S)
      (FoldedTape.inputStart S ((raw a n).map FCStage.decode)) k = none) ↔
      Nonempty (Fin n ↪ outputs a)) :
    Threshold (L (make r q g S e hr)) (outputs e) := by
  intro n
  unfold FCExact.hitSet
  rw [←success,base_exact,←hs,←FoldedTape.direct_halting_iff]
  exact and_congr_right fun _ => (lift_halts r (FoldedTape.folded S)
    (.inr (S.start,false)) _ 0 (Nat.zero_le _)).symm

theorem initial_stage (i : Key (input (make r q g S e hr))) :
    ((init (make r q g S e hr)).state i).val.q.1.val = 0 := by
  let D := make r q g S e hr
  obtain ⟨n,b,_,h⟩ := (keys_ok D.a D.s i.val).mp i.property
  rw [init_eq D i n b h]
  rfl

noncomputable def delay (i : Key (input (make r q g S e hr))) :
    Prelude ((L (make r q g S e hr)).switch i) r where
  d x := x.val.q.1.val
  start := initial_stage r hr q g S e i
  endpt x h := late r (FoldedTape.folded S) (.inr (S.start,false)) x.val h
  slow x y h := increments r (FoldedTape.folded S) (.inr (S.start,false)) x.val y.val h

theorem seed : Seed (L (make r q g S e hr)) := by
  let D := make r q g S e hr
  let i : Key (input D) := ⟨key D.s 2 0,(keys_ok D.a D.s _).mpr ⟨2,0,by decide,rfl⟩⟩
  let x := (init D).state i
  have h : x.val.q.1.val < r := (initial_stage r hr q g S e i).symm ▸ hr
  obtain ⟨y,hy⟩ := early r (FoldedTape.folded S) (.inr (S.start,false)) x.val h
  have hyw := (FCBounded.clipped_width D.m x.val y hy).trans x.property
  exact ⟨i,le_of_eq (keyCount D.s 2 0).symm,x,⟨y,hyw⟩,hy⟩

theorem sourced : ∃ (T : Type) (t : Table T) (gamma : Table TapeAlphabet)
    (M : FoldedTape.Source T TapeAlphabet), ∀ s (hs : 0 < s) a,
      let D := make s t gamma M a hs
      Threshold (L D) (outputs a) ∧ Seed (L D) ∧ (∀ i, Nonempty (Prelude ((L D).switch i) s)) ∧
      Nonempty (FCRawSwitch.Presentation (source (input D)) (L D)) := by
  obtain ⟨T,hT,M,hM⟩ := FCAssemble.finiteSource
  let t := witnessTable T
  let gamma := witnessTable TapeAlphabet
  refine ⟨T,t,gamma,M,?_⟩
  intro s hs a
  let D := make s t gamma M a hs
  exact ⟨threshold s hs t gamma M a hM,seed s hs t gamma M a, fun i => ⟨delay s hs t gamma M a i⟩,
      ⟨presentation (input D) (init D)⟩⟩

end FCKey
#print axioms FCKey.sourced
