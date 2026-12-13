import FCRealize

namespace FCFixedOrdinary
open Nat.Partrec (Code)
open Denumerable A07Standard FCStage FCComplete Machines SerializedReductions FCGirth FCUniversalLift

def fixed (q c : ℕ) := ∃ g, NatCodec.interpretGraph c = some g ∧ Proper g q

def Structural (r : ℕ) (g : GraphImage) :=
  (∀ x y : Vert g, Adj g x y → x.val.length = y.val.length) ∧
  (∀ x y, Adj g x y → Adj g y x) ∧ (∀ x, ¬ Adj g x x) ∧
  Safe (Adj g) (2*r+1) ∧ HasClique (Adj g) 2 ∧ ∀ m, HasClique (Adj g) m → m ≤ 2

theorem structural {r e : ℕ} {g : GraphImage} (h : Profile r e g) : Structural r g :=
  ⟨fun x y => h.equalLength x.val y.val,h.symm,h.irreflexive,h.odd,h.clique⟩

theorem upper (k : ℕ) :
    REPred (fun n => ¬fixed (k+1) n) := by
  let c : Certificate (fun n => ¬fixed (k+1) n) := {
    test := fun n t => !(PrimFiniteColor.test (n,k,t))
    testComputable := (Primrec.not.comp
      (PrimFiniteColor.test_prim.comp (Primrec.fst.pair ((Primrec.const k).pair Primrec.snd)))).to_comp.to₂
    characterize := by
      intro n
      have eq : fixed (k+1) n ↔ ∀ t, PrimFiniteColor.test (n,k,t) = true := by
        simp only [fixed, PrimFiniteColor.test_correct,NatUpper.testFC]
        cases hn : NatCodec.interpretGraph n with
        | none => simp
        | some g =>
          simp only [Option.some.injEq, Proper,localColorValid_correct]
          rw [show (∃ g', g = g' ∧ ∃ c : List Bool → Fin (k+1), properColor (vertex g') (edge g') c) ↔ ∃ c : List Bool → Fin (k+1), properColor (vertex g) (edge g) c from ⟨by rintro ⟨_,rfl,h⟩; exact h, fun h => ⟨g,rfl,h⟩⟩]
          exact (finite_color_compact boolTable _ _ _).symm
      rw [eq,not_forall]
      simp }
  exact c.recursivelyEnumerable

def score (q : ℕ) (x : ℕ × ℕ) : ℕ :=
  (Code.evaln x.2 (ofNat Code x.1) 0).elim 0 (fun _ => q-1)

theorem score_prim (q : ℕ) : Primrec (score q) := by
  have h : Primrec (fun x : ℕ × ℕ => Code.evaln x.2 (ofNat Code x.1) 0) :=
    Code.evaln_prim.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair
      (Primrec.const 0))
  refine (Primrec.option_casesOn h (Primrec.const 0) (Primrec.const (q-1)).to₂).of_eq ?_
  intro p
  unfold score
  cases Code.evaln _ _ _ <;> rfl

theorem threshold (q : ℕ) (hq : 2 ≤ q) (n k : ℕ) :
    (∀ s, score q (n,s)+2 ≤ k) ↔ (2 ≤ k ∧ (halts n → q+1 ≤ k)) := by
  constructor
  · intro h
    refine ⟨by have := h 0;omega,?_⟩
    intro hh
    obtain ⟨s,hs⟩ := Code.evaln_complete.mp (show (query n).get hh ∈ query n from Part.get_mem hh)
    rw [Option.mem_def] at hs
    have hb := h s
    simp only [score,hs,Option.elim_some] at hb
    omega
  · rintro ⟨hk,h⟩ s
    unfold score
    cases hs : Code.evaln s (ofNat Code n) 0 with
    | none => exact hk
    | some a =>
      have := h (Code.evaln_sound hs).fst
      simp; omega

theorem hard (r q : ℕ) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    ∃ (f : ℕ → ℕ) (g : ℕ → GraphImage), Primrec f ∧ Function.Injective f ∧
      (∀ e, NatCodec.interpretGraph (f e) = some (g e)) ∧
      (∀ e, (g e).edges = (g 0).edges) ∧ (∀ e, Structural r (g e)) ∧
      (∀ e k, Proper (g e) k ↔ 2 ≤ k ∧ (halts e → q+1 ≤ k)) ∧
      (∀ e, ¬halts e ↔ fixed q (f e)) := by
  obtain ⟨u,v,_,hu,iu,hp,hpr,_,he,_⟩ := FCFiberReduction.fibers r hr
  obtain ⟨t,ht,it,hout⟩ := FCRealize.ranged (score q) (score_prim q).to_comp
  have hb e k := (FCRealize.profile hout e (hpr (t e)) k).trans (threshold q hq e k)
  refine ⟨u ∘ t,v ∘ t,hu.comp ht,iu.comp it,fun e => hp (t e),
    fun e => (he _).trans (he _).symm,fun e => structural (hpr _),hb,?_⟩
  intro e
  simp [fixed,hp,hb,hq]

theorem complete (q : ℕ) (hq : 2 ≤ q) : PiOneComplete (fixed q) := by
  obtain ⟨f,_,hf,_,_,_,_,_,h⟩ := hard 2 q le_rfl hq
  refine ⟨?_,fun _ hp => (fixedInput_piOneComplete.2 _ hp).compose ⟨f,hf.to_comp,h⟩⟩
  cases q with
  | zero => omega
  | succ k => exact upper k

#print axioms hard
#print axioms complete
end FCFixedOrdinary
