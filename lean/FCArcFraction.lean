import FCArcColors
import Mathlib.Data.Fintype.Prod

namespace FCArc
open Machines FCGirth
variable {A : Type} (a : Table A) (v : DFA A) (e : DFA (PadPair A))

abbrev Vert (v : DFA A) := {x : List A // acc v x}
def Adj (v : DFA A) (e : DFA (PadPair A)) (x y : Vert v) := acc e (zipPad x.val y.val)
def SafeAt (v : DFA A) (e : DFA (PadPair A)) (g : ℕ) := Safe (Adj v e) g

/-- Give every independent set occurrence weight 4 / |Ω|. Its total is 4;
at every vertex ≥1 because |Ω| ≤ 4⋅#occurrences. Repetitions are allowed.
The condition holds even for non-injective finite maps, hence for every finite subgraph. -/
def FractionFour (v : DFA A) (e : DFA (PadPair A)) : Prop :=
  ∀ I : Type, ∀ [Fintype I], ∀ c : I → Vert v, ∃ (Ω : Type) (_ : Fintype Ω),
   0 < Fintype.card Ω ∧ ∃ keep : Ω → I → Bool,
     (∀ w i j, Adj v e (c i) (c j) → keep w i = true → keep w j ≠ true) ∧
     ∀ i, Fintype.card Ω ≤ 4 * (Finset.univ.filter (fun w => keep w i = true)).card

theorem quarter {X : Type} [Fintype X] [DecidableEq X] (x y : X) (h : x ≠ y) :
    Fintype.card (X → Bool) ≤ 4 * (Finset.univ.filter
      (fun w : X → Bool => (!w x && w y) = true)).card := by
  classical
  let p : (X → Bool) → Prop := fun w => (!w x && w y) = true
  let fix := fun w : X → Bool => Function.update (Function.update w x false) y true
  have hp (w : X → Bool) : p (fix w) := by simp [p,fix,h]
  let f : (X → Bool) → (Bool × Bool) × {w // p w} :=
    fun w => ((w x,w y),⟨fix w,hp w⟩)
  have hi : Function.Injective f := by
    intro u w he
    have ht : fix u = fix w := congrArg (fun z => z.2.val) he
    funext z
    by_cases hx : z=x
    · subst z; exact congrArg (fun s => s.1.1) he
    by_cases hy : z=y
    · subst z; exact congrArg (fun s => s.1.2) he
    simpa [fix,hx,hy] using congrFun ht z
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_subtype] at hc
  exact hc

theorem representative (b : Vert (V a v e)) :
    ∃ x, acc (arc a v e) x ∧ b.val = bits a x := (vert ..).mp b.property

theorem odd {g : ℕ} (hs : ScopeEnd.simpleOn v e) (hg : SafeAt v e g) :
    SafeAt (V a v e) (E a) g := by
  choose rep valid name using representative a v e
  let src := fun x => (⟨fst (rep x),((arc_ok ..).mp (valid x)).1⟩ : Vert v)
  have ha (x y : Vert (V a v e)) (h : Adj _ (E a) x y) : Adj v e (src x) (src y) := by
    rw [Adj,name x,name y,exactE] at h
    exact adjacent a v e hs _ _ (valid x) (valid y) h
  intro n x w hn
  exact hg n _ (mapWalk src ha w) hn

theorem fractional : FractionFour (V a v e) (E a) := by
  classical
  intro I hI c
  choose rep valid name using representative a v e
  let φ : I × Bool → List A := fun ⟨i,b⟩ => if b then snd (rep (c i)) else fst (rep (c i))
  let X := Set.range φ
  letI : Fintype X := Fintype.ofSurjective (fun i => (⟨φ i,⟨i,rfl⟩⟩ : X)) (by rintro ⟨_,i,rfl⟩; exact ⟨i,rfl⟩)
  let s := fun i => (⟨fst (rep (c i)),(show _ ∈ X from ⟨(i,false),rfl⟩)⟩ : X)
  let t := fun i => (⟨snd (rep (c i)),(show _ ∈ X from ⟨(i,true),rfl⟩)⟩ : X)
  have hne (i) : s i ≠ t i := by
    intro he
    have hh : fst (rep (c i)) = snd (rep (c i)) := congrArg Subtype.val he
    have hl := ((arc_ok ..).mp (valid (c i))).2.2.1
    rw [hh] at hl
    exact lt_ir _ _ hl
  let keep := fun (w : X → Bool) i => !w (s i) && w (t i)
  refine ⟨X → Bool,inferInstance,Fintype.card_pos,keep,?_,fun i => quarter _ _ (hne i)⟩
  intro w i j h hi hj
  rw [Adj,name (c i), name (c j),exactE] at h
  simp only [keep,Bool.and_eq_true,Bool.not_eq_true'] at hi hj
  rcases h with he|he
  · have hh : t i = s j := Subtype.ext he
    exact Bool.noConfusion (hi.2.symm.trans ((congrArg w hh).trans hj.1))
  · have hh : s i = t j := Subtype.ext he
    exact Bool.noConfusion (hi.1.symm.trans ((congrArg w hh).trans hj.2))

theorem arc_transfer (hs : ScopeEnd.simpleOn v e) (hl : Equal v e) :
    ScopeEnd.simpleOn (V a v e) (E a) ∧ Equal (V a v e) (E a) ∧
    (finiteColor (V a v e) (E a) ↔ finiteColor v e) ∧
    (regularColor (V a v e) (E a) ↔ regularColor v e) ∧
    (∀ g, SafeAt v e g → SafeAt (V a v e) (E a) g) ∧
    FractionFour (V a v e) (E a) :=
  ⟨binary_simple ..,binary_equal a v e,finite a v e hs hl,regular a v e hs hl,
   fun _ => odd a v e hs,fractional a v e⟩

#print axioms quarter
#print axioms arc_transfer
end FCArc
