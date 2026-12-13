import FCComplete
namespace FCProductAudit
open FCLayer FCGirth

theorem safe_equiv {m : ℕ} {V : Fin m → Type}
    (E : (i : Fin m) → V i → V i → Prop)
    (nonempty : ∀ i, Nonempty (V i)) (ir : ∀ i x, ¬E i x x) (g : ℕ) :
    Safe (ProdEdge E) g ↔ ∀ i, Safe (E i) g := by
  classical
  refine ⟨?_,safeProd⟩
  intro h i n x w hn
  let a := fun j => Classical.choice (nonempty j)
  let f := fun x : V i => Function.update a i x
  apply h n (f x) _ hn
  refine mapWalk f ?_ w
  intro p q hpq
  refine ⟨?_,?_⟩
  · intro j
    by_cases he : j = i
    · subst j
      right; simpa [f] using hpq
    · left; simp [f,he]
  · have hc : changed (f p) (f q) = {i} := by
      ext j
      by_cases he : j = i
      · subst j
        have hne : p ≠ q := by rintro rfl; exact ir _ _ hpq
        simp [changed,f,hne]
      · simp [changed,f,he]
    rw [hc]; simp

/-- The square survives the full local palette condition; the vertices
    are distinct already before palette coordinates are inspected. -/
def Square {X : Type} (E : X → X → Prop) :=
    ∃ x y z u, x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ y ≠ z ∧ y ≠ u ∧ z ≠ u ∧
      E x y ∧ E y z ∧ E z u ∧ E u x

def Twin {X : Type} (E : X → X → Prop) (n : ℕ)
    (x y : (Fin 2 → X) × (Fin 2 → Fin n)) :=
  ProdEdge (V := fun _ : Fin 2 => X) (fun _ => E) x.1 y.1 ∧ ∀ i, x.2 i ≠ y.2 i

theorem four_cycle {X : Type} (E : X → X → Prop) (n : ℕ) (hn : 2 ≤ n)
    {a b : X} (h : a ≠ b) (ab : E a b) (ba : E b a) :
    Square (Twin E n) := by
  let enc := fun x y : X => fun i : Fin 2 => if i = 0 then x else y
  let c : Fin n := ⟨0,by omega⟩
  let d : Fin n := ⟨1,by omega⟩
  let p := fun (x y : X) (z : Fin n) => (enc x y,fun _ : Fin 2 => z)
  have dif : ∀ x y z u r s, x ≠ z ∨ y ≠ u → p x y r ≠ p z u s := by
    intro x y z u r s hx he
    rcases hx with hx|hx
    · exact hx (congrArg (fun f => f.1 0) he)
    · exact hx (congrArg (fun f => f.1 1) he)
  have ax : ∀ x y z r s, x ≠ y → E x y → r ≠ s → Twin E n (p x z r) (p y z s) := by
    intro x y z r s hxy exy hrs
    refine ⟨⟨?_,?_⟩,fun _ => hrs⟩
    · intro i
      by_cases hi : i = 0
      · right; simp [p,enc,hi,exy]
      · left; simp [p,enc,hi]
    · have hc : changed (enc x z) (enc y z) = {0} := by
        ext i; by_cases hi : i = 0 <;> simp [changed,enc,hi,hxy]
      change (changed (enc x z) (enc y z)).card % 2 = 1
      rw [hc];simp
  have ay : ∀ x y z r s, x ≠ y → E x y → r ≠ s → Twin E n (p z x r) (p z y s) := by
    intro x y z r s hxy exy hrs
    refine ⟨⟨?_,?_⟩,fun _ => hrs⟩
    · intro i
      by_cases hi : i = 0
      · left; simp [p,enc,hi]
      · right; simp [p,enc,hi,exy]
    · have hc : changed (enc z x) (enc z y) = {1} := by
        ext i
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl|rfl <;> simp [changed,enc,hxy]
      change (changed (enc z x) (enc z y)).card % 2 = 1
      rw [hc];simp
  have hcd : c ≠ d := by simp [c,d]
  exact ⟨p a a c,p b a d,p b b c,p a b d,
    dif _ _ _ _ _ _ (.inl h),dif _ _ _ _ _ _ (.inl h),dif _ _ _ _ _ _ (.inr h),
    dif _ _ _ _ _ _ (.inr h),dif _ _ _ _ _ _ (.inl h.symm),dif _ _ _ _ _ _ (.inl h.symm),
    ax _ _ _ _ _ h ab hcd,ay _ _ _ _ _ h ab hcd.symm,
    ax _ _ _ _ _ h.symm ba hcd,ay _ _ _ _ _ h.symm ba hcd.symm⟩
#print axioms safe_equiv
#print axioms four_cycle

theorem carry {X Y : Type} {E : X → X → Prop} {R : Y → Y → Prop}
    (f : X → Y) (inj : Function.Injective f)
    (edge : ∀ x y, E x y → R (f x) (f y)) (h : Square E) : Square R := by
  obtain ⟨x,y,z,w,a,b,c,d,e,f',u,v,s,t⟩ := h
  exact ⟨f x,f y,f z,f w,inj.ne a,inj.ne b,inj.ne c,inj.ne d,inj.ne e,inj.ne f',
    edge _ _ u,edge _ _ v,edge _ _ s,edge _ _ t⟩

theorem switchSquare (M : FCSwitch.Library) (s : FCSwitch.Seed M) :
    Square (FCSwitch.Full M) := by
  let F := FCSwitch.family M
  obtain ⟨i,hi,a,b,he⟩ := FCSwitch.seeded M s
  have hn : a ≠ b := by rintro rfl;exact F.ir i _ he
  have hh := four_cycle (F.E i) (F.n i) hi hn he (FCSwitch.symm (M.switch i) _ _ he)
  let l : FCExact.Layer F := ⟨2,by decide,fun _ => i⟩
  let f := fun z : FCExact.Block F l => (⟨l,z⟩ : FCExact.Vertex F)
  have inj : Function.Injective f := by
    intro u v h
    exact eq_of_heq (Sigma.mk.inj h).2
  exact carry f inj (fun a b h => FCExact.Edge.slot l a b h) hh

open FCKey FCUniversal Machines FCUniversalLift

theorem binarySquare {A Q G : Type} (D : Setup A Q G) (s : FCSwitch.Seed (L D)) :
    Square (Adj (FCComplete.represented D)) := by
  letI := (FCWordDFA.dom (atlas D) eligible).tab.eq
  let P := FCTapeAdapter.presentation (input D) (init D)
  let T := FCDisplay.tapeTrack (input D) (init D) marks (fun _ => rfl)
  have H : Spec eligible P T (FCWordDFA.letters (atlas D))
      (FCUniversal.family D) (relation D) (param D) :=
    ⟨FCUniversal.vertex D,FCUniversal.pair D⟩
  exact carry (FCUniversalLift.name H) (bij H).1
    (fun a b h => (FCUniversalLift.pair H a b).mpr h) (switchSquare _ s)

theorem everyBinarySquare {Q : Type} (r e : ℕ) (hr : 0 < r) (q : Table Q)
    (g : Table A07Standard.TapeAlphabet) (M : FoldedTape.Source Q A07Standard.TapeAlphabet) :
    Square (Adj (FCComplete.represented (make r q g M e hr))) :=
  binarySquare _ (FCKey.seed r hr q g M e)
#print axioms everyBinarySquare
end FCProductAudit
