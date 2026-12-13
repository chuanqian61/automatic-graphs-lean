import FCUniversalLift
import FCUniversal

namespace FCGuardAudit
open FCGirth FCUniversalLift FCSwitch Machines SerializedReductions FCBinary

theorem full_symm {L : Library} {x y : FCDisplay.Point L} (h : Full L x y) : Full L y x := by
  classical
  cases h with
  | slot M u v h =>
    refine FCExact.Edge.slot M v u ⟨⟨?_,?_⟩,?_⟩
    · intro i
      rcases h.1.1 i with he | he
      · exact Or.inl he.symm
      · exact Or.inr (FCSwitch.symm _ _ _ he)
    · have hh : FCLayer.changed v.1 u.1 = FCLayer.changed u.1 v.1 := by
        ext i
        simp only [FCLayer.changed,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ne_comm
      rw [hh]; exact h.1.2
    · exact fun i => Ne.symm (h.2 i)

theorem full_irrefl {L : Library} (x : FCDisplay.Point L) : ¬ Full L x x := by
  intro h
  cases h with
  | slot M u _ h => exact h.2 ⟨0,M.pos⟩ rfl

variable {A C S : Type} {D : FCRawSwitch.Source A} {L : Library}
    {e : A → Bool} {P : FCRawSwitch.Presentation D L} {T : FCMark.Track e P}
    {a : Table (Letter A)} {f : PrimDFA.Family C (Letter A) S}
    {d : DFA (Letter A × Letter A)} {p : C}

theorem simple [DecidableEq S] (H : Spec e P T a f d p) :
    (∀ x, ¬ Adj (image a f d p) x x) ∧ (∀ x y, Adj (image a f d p) x y → Adj (image a f d p) y x) :=
  ⟨fun _ h => full_irrefl _ ((reflect H _ _).mpr h),
   fun _ _ h => (reflect H _ _).mp (full_symm ((reflect H _ _).mpr h))⟩

theorem walk_length {n : ℕ} {x y : Vert (image a f d p)} (w : Walk (Adj (image a f d p)) n x y) :
    x.val.length = y.val.length := by
  induction w with
  | nil => rfl
  | step _ h ih => exact ih.trans (FCUniversalLift.length (a:=a) (f:=f) (d:=d) (p:=p) _ _ h)

theorem finite_component (x : Vert (image a f d p)) :
    {y | ∃ n, Nonempty (Walk (Adj (image a f d p)) n x y)}.Finite := by
  let C := {y | ∃ n, Nonempty (Walk (Adj (image a f d p)) n x y)}
  have eq (y : C) : x.val.length = y.val.val.length := by
    obtain ⟨n,⟨h⟩⟩ := y.property
    exact walk_length h
  let b : C → (Fin x.val.length → Bool) :=
    fun y i => y.val.val.get (Fin.cast (eq y) i)
  have hi : Function.Injective b := by
    intro y z h
    apply Subtype.ext
    apply Subtype.ext
    apply List.ext_getElem ((eq y).symm.trans (eq z))
    intro i hy hz
    exact congrFun h ⟨i,(eq y).symm ▸ hy⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective b hi)

variable {Q G : Type} (M : FCKey.Setup A Q G)

/-- Holding the source fixed, not just the finite alphabet. Changing the seed
    changes only the literal guard; the entire binary edge table is identical. -/
theorem fixed_edge (t : List A) (p' : List ℕ) :
    (image (FCWordDFA.letters (FCUniversal.atlas {M with s:=t}))
      (FCUniversal.family {M with s:=t}) (FCUniversal.relation {M with s:=t}) p').edges =
    (image (FCWordDFA.letters (FCUniversal.atlas M))
      (FCUniversal.family M) (FCUniversal.relation M) (FCUniversal.param M)).edges := by
  rfl

#print axioms simple
#print axioms finite_component
#print axioms fixed_edge
end FCGuardAudit
