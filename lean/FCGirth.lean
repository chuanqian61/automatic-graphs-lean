import FCExact

namespace FCGirth
open FCLayer
variable {m n : ℕ} {V : Fin m → Type}
inductive Walk {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop
| nil (x) : Walk R 0 x x
| step {n x y z} (a : Walk R n x y) (b : R y z) : Walk R (n+1) x z

/-- Odd girth ≥ g directly in the closed-walk formulation. -/
def Safe {X : Type} (R : X → X → Prop) (g : ℕ) :=
  ∀ n x, Walk R n x x → n % 2 = 1 → g ≤ n

theorem projLengths {E : (i : Fin m) → V i → V i → Prop}
    {x y : (i : Fin m) → V i} (w : Walk (ProdEdge E) n x y) :
    ∃ d : Fin m → ℕ, (∀ i, d i ≤ n ∧ Walk (E i) (d i) (x i) (y i)) ∧
       (Finset.univ.filter (fun i => d i % 2 = 1)).card % 2 = n % 2 := by
  classical
  induction w with
  | nil x => exact ⟨fun i => 0,fun _ => ⟨le_refl _,.nil _⟩,by simp⟩
  | @step n x y z a b ih =>
    obtain ⟨d,hd,ho⟩ := ih
    let d' := fun i => if y i = z i then d i else d i + 1
    refine ⟨d',?_,?_⟩
    · intro i
      obtain ⟨hl,hw⟩ := hd i
      unfold d'
      by_cases he : y i = z i
      · rw [if_pos he,←he]
        exact ⟨by omega,hw⟩
      · rw [if_neg he]
        exact ⟨by omega,.step hw ((b.1 i).resolve_left he)⟩
    · let c := fun i (v : V i) => (⟨(if y i = v then d i else d i + 1) % 2,
            Nat.mod_lt _ (by decide)⟩ : Fin 2)
      have hdif : ∀ i, y i ≠ z i → c i (y i) ≠ c i (z i) := by
        intro i hi
        simp [c,hi]
        omega
      have hh := parity_sum y z c hdif Finset.univ
      have hc := b.2
      unfold changed at hc
      rw [hc] at hh
      have eq : ∀ i, (c i (y i)).val = d i % 2 := by intro i; simp [c]
      simp only [eq] at hh
      change (Finset.univ.filter (fun i => (c i (z i)).val = 1)).card % 2 = (n+1) % 2
      omega

theorem safeProd {g : ℕ} {E : (i : Fin m) → V i → V i → Prop}
    (safe : ∀ i, Safe (E i) g) : Safe (ProdEdge E) g := by
  intro n x w hn
  obtain ⟨d,hd,ho⟩ := projLengths w
  rw [hn] at ho
  by_contra hg
  have hno : ∀ i, d i % 2 ≠ 1 := fun i h => hg ((safe i _ _ (hd i).2 h).trans (hd i).1)
  simp [hno] at ho

theorem mapWalk {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    {a b : X} (f : X → Y) (edge : ∀ x y, R x y → S (f x) (f y))
    (w : Walk R n a b) : Walk S n (f a) (f b) := by
  induction w with
  | nil => exact .nil _
  | step a b ih => exact .step ih (edge _ _ b)

open FCExact
variable {F : Family} {g : ℕ}

theorem layerWalk {x y : Vertex F} (w : Walk (Edge F) n x y) :
    ∃ (L : Layer F) (a b : Block F L), x = ⟨L,a⟩ ∧ y = ⟨L,b⟩ ∧ Walk (blockEdge F L) n a b := by
  induction w with
  | nil x => exact ⟨_,x.2,x.2,rfl,rfl,.nil _⟩
  | step a b ih =>
    cases b with
    | slot L y z edge =>
      obtain ⟨L',x,y',rfl,he,hw⟩ := ih
      cases he
      exact ⟨_,x,z,rfl,rfl,.step hw edge⟩

theorem safeTotal (safe : ∀ i, Safe (F.E i) g) : Safe (Edge F) g := by
  intro n x w hn
  obtain ⟨L,a,b,rfl,he,hw⟩ := layerWalk w
  cases he
  exact safeProd (fun j : Fin L.m => safe (L.key j)) _ _ (mapWalk
    (fun x : Block F L => x.1) (fun _ _ e => e.1) hw) hn

theorem triangleFree (safe : ∀ i, Safe (F.E i) g) (hg : 3 < g)
    (x y z : Vertex F) (hxy : Edge F x y) (hyz : Edge F y z) (hzx : Edge F z x) : False :=
  Nat.not_le_of_lt hg (safeTotal safe 3 x (.step (.step (.step (.nil x) hxy) hyz) hzx) rfl)

#print axioms safeTotal
#print axioms triangleFree

def HasClique {X : Type} (R : X → X → Prop) (k : ℕ) : Prop :=
  ∃ f : Fin k → X, Function.Injective f ∧ ∀ i j, i ≠ j → R (f i) (f j)

/-- Exact maximum, stated by existence of a 2-clique and the universal upper bound. -/
theorem cliqueTwo (safe : ∀ i, Safe (F.E i) g) (hg : 3 < g)
    (symm : ∀ i x y, F.E i x y → F.E i y x)
    (seed : ∃ i : F.I, 2 ≤ F.n i ∧ ∃ a b, F.E i a b) :
    HasClique (Edge F) 2 ∧ ∀ k, HasClique (Edge F) k → k ≤ 2 := by
  constructor
  · obtain ⟨i,hi,a,b,he⟩ := seed
    obtain ⟨x,y,hxy⟩ := edge_of_factor F i hi a b he
    have hyx : Edge F y x := by
      cases hxy with
      | slot L x y edge =>
        apply Edge.slot
        refine ⟨⟨?_,?_⟩,fun j => Ne.symm (edge.2 j)⟩
        · intro j
          exact (edge.1.1 j).imp Eq.symm (symm _ _ _)
        · have hc := edge.1.2
          unfold changed at hc ⊢
          have heq : changed y.1 x.1 = changed x.1 y.1 := by
            ext j
            simp only [changed, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ne_comm
          unfold changed at heq
          rw [heq]
          exact hc
    have hne : x ≠ y := by
      intro h
      subst y
      exact triangleFree safe hg x x x hxy hxy hxy
    let f := fun j : Fin 2 => if j.val = 0 then x else y
    refine ⟨f,?_,?_⟩
    · intro j k hjk
      unfold f at hjk
      split at hjk <;> split at hjk <;> first | omega | exact False.elim (hne hjk) | exact False.elim (hne hjk.symm)
    · intro j k hjk
      unfold f
      split <;> split <;> first | omega | exact hxy | exact hyx
  · rintro k ⟨f,_,hc⟩
    by_cases h : k ≤ 2
    · exact h
    exfalso
    let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,by omega⟩
    let c : Fin k := ⟨2,by omega⟩
    exact triangleFree safe hg _ _ _ (hc a b (by simp [a,b])) (hc b c (by simp [b,c])) (hc c a (by simp [c,a]))

#print axioms cliqueTwo
end FCGirth
