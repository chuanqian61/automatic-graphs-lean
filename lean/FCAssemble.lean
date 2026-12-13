import FCSemanticSource
import FCBounded
import StandardSource
import DirectInput

namespace FCAssemble
open A07Standard Tape FCWidth FCSwitch FCStage
open Turing

-- Same support-restriction argument as A07 StandardSource, whose lemma is private.
private theorem asSource_supported {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (m : Turing.TM0.Machine Γ Λ) {S : Set Λ} (h : Turing.TM0.Supports m S) :
    FoldedTape.ClosedSupport (asSource m) S := by
  refine ⟨h.1,?_⟩
  intro q g p a d hq he
  cases hx : m q g with
  | none => simp [asSource,RelativeTapeBridge.source,relMachine,hx] at he
  | some z =>
    obtain ⟨p',cmd⟩ := z
    have hEq : p'=p := by
      cases cmd with
      | write b =>
        simp [asSource,RelativeTapeBridge.source,relMachine,hx,command] at he
        exact he.1
      | move c =>
        cases c <;> simp [asSource,RelativeTapeBridge.source,relMachine,hx,command] at he <;> exact he.1
    subst p'
    exact h.2 hx hq

theorem finiteSource : ∃ (Q : Type) (_ : Fintype Q)
    (m : FoldedTape.Source Q TapeAlphabet), ∀ e n,
    (∃ k, Frames.run (FoldedTape.idealStep m)
      (FoldedTape.inputStart m ((raw e n).map FCStage.decode)) k = none) ↔
      Nonempty (Fin n ↪ outputs e) := by
  classical
  obtain ⟨U,hU⟩ := raw_machine
  letI := U.labelInit
  let Q := {q : U.labels // q ∈ U.support}
  let m := FoldedTape.restrictSource (asSource U.machine) (asSource_supported U.machine U.closed)
  refine ⟨Q,inferInstance,m,?_⟩
  intro e n
  rw [FoldedTape.restrict_halts_iff]
  exact (source_halts_iff ..).trans (hU e n)

variable {Q G : Type}

theorem last (m : Tape.Machine Q G) (c : Config Q G) :
    (∃ n, Frames.run (next m) c n = none) ↔
    (∃ n d, Frames.run (next m) c n = some d ∧ m.act d.q d.head = none) := by
  constructor
  · rintro ⟨n,hn⟩
    induction n generalizing c with
    | zero => contradiction
    | succ n ih =>
      cases h : next m c with
      | none =>
        refine ⟨0,c,rfl,?_⟩
        simpa [next] using h
      | some d =>
        obtain ⟨k,b,hk,hb⟩ := ih d (by simpa [Frames.run,h] using hn)
        exact ⟨k+1,b,by simpa [Frames.run,h] using hk,hb⟩
  · rintro ⟨n,d,hn,hd⟩
    exact ⟨n+1,by rw [FoldedTape.run_add,hn]; simp [Frames.run,next,hd]⟩

variable (r : ℕ) (hr : 0 < r) (m : Tape.Machine Q G) (c : ℕ → Config Q G)

structure Idx where
  n : ℕ
  pos : 0 < n
  W : ℕ
  fits : width (c n) ≤ W

def initial (i : Idx c) : FCBounded.Row Q G i.W :=
  ⟨pad m (c i.n) (i.W-width (c i.n)),by rw [pad_width, Nat.add_sub_of_le i.fits]⟩

def catalog (R : 0 < r) : Library where
  I := Idx c
  n := Idx.n
  switch := fun i => FCBounded.machine m r R (initial m c i)

theorem run_iff (n : ℕ) :
    (0 < n ∧ ∃ t, Frames.run (next m) (c n) t = none) ↔
      ∃ i, (catalog r m c hr).n i = n ∧
        Hits ((catalog r m c hr).switch i) ((catalog r m c hr).switch i).start := by
  rw [last,halts_exact]
  constructor
  · rintro ⟨hn,W,hw,h⟩
    let i : Idx c := ⟨n,hn,W,hw⟩
    exact ⟨i,rfl,(FCBounded.hit_iff m r hr (initial m c i)).mpr h⟩
  · rintro ⟨i,rfl,h⟩
    change Idx c at i
    exact ⟨i.pos,i.W,i.fits,(FCBounded.hit_iff m r hr (initial m c i)).mp h⟩

theorem seed : Seed (catalog r m c hr) := by
  let i : Idx c := ⟨2,by decide,width (c 2),le_refl _⟩
  exact ⟨i,le_refl _, FCBounded.seed m r hr (initial m c i)⟩

def library (hr : 0 < r) (S : FoldedTape.Source Q TapeAlphabet) (e : ℕ) :=
  catalog r (FoldedTape.folded S)
    (fun n => FoldedTape.directInput S ((raw e n).map FCStage.decode)) hr

theorem sourced : ∃ (Q : Type) (_ : Fintype Q) (S : FoldedTape.Source Q TapeAlphabet),
    ∀ r (hr : 0 < r) e, Threshold (library r hr S e) (outputs e) := by
  obtain ⟨Q',hQ,S,hS⟩ := finiteSource
  refine ⟨Q',hQ,S,?_⟩
  intro R hR e n
  unfold FCExact.hitSet library
  rw [← run_iff, FoldedTape.direct_halting_iff, hS]

open AutoGraphs FCGirth

/-- One fixed finite source machine, simultaneous for all positive prelude
lengths and all c.e. indices. The graph here is the actual sum of the finite
configurations with arbitrary many independent slots, not a DFA presentation. -/
theorem assembled : ∃ (Q : Type) (_ : Fintype Q) (S : FoldedTape.Source Q TapeAlphabet),
    ∀ r (hr : 2 ≤ r) e, let L := library r (by omega) S e
    Safe (Full L) (2*r+1) ∧
    (HasClique (Full L) 2 ∧ ∀ k, HasClique (Full L) k → k ≤ 2) ∧
    ((∃ q, Nonempty (Coloring (Full L) q)) ↔ FCFIN.FIN e) ∧
    (∀ [Fintype (outputs e)] (q : ℕ),
      Nonempty (Coloring (Full L) q) ↔ max 2 (Fintype.card (outputs e)) ≤ q) ∧
    ((outputs e).Infinite → ∀ q, ¬ Nonempty (Coloring (Full L) q)) := by
  obtain ⟨Q',hQ,S,hS⟩ := sourced
  refine ⟨Q',hQ,S,?_⟩
  intro R hR e
  let hp : 0 < R := by omega
  let L := library R hp S e
  have t : Threshold L (outputs e) := hS R hp e
  have s : Seed L := FCAssemble.seed R hp (FoldedTape.folded S) (fun n => FoldedTape.directInput S ((raw e n).map FCStage.decode)) 
  let p : ∀ i, Prelude (L.switch i) R :=
    fun i => FCBounded.prelude (FoldedTape.folded S) R hp (initial (FoldedTape.folded S) (fun n => FoldedTape.directInput S ((raw e n).map FCStage.decode)) i)
  exact ⟨isolatedGirth L p,clique L p hR s,(finIff L _ t s).trans (finite_iff e),
    fun q => finiteExact L _ t s q, infiniteExact L _ t s⟩
end FCAssemble
#print axioms FCAssemble.sourced
#print axioms FCAssemble.assembled
