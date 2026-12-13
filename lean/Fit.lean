import History
namespace History
open Checks
variable {C Q : Type}
def fits (size : C → Nat) (b : Nat) (r : Row C) :=
  r.tick + 3 ≤ r.size ∧ size r.payload ≤ b * (r.size - 2)

theorem memBatch {f : Nat → C} {w i n : Nat} {r : Row C}
    (h : r ∈ batch f w i n) :
    ∃ j, i≤j ∧ j<i+n ∧ r=⟨f j,j,w⟩ := by
  induction n generalizing i with
  | zero => simp [batch] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact ⟨i,by omega,by omega,rfl⟩
    · obtain ⟨j,hl,hr,rfl⟩ := ih hm
      exact ⟨j,by omega,by omega,rfl⟩

theorem widthBound {R : C → C → Prop} {size : C → Nat} {b : Nat}
    (bound : ∀ x y, R x y → size y ≤ size x + b)
    (f : Nat → C) (n : Nat) (small : size (f 0) ≤ b)
    (h : ∀ i, i<n → R (f i) (f (i+1))) :
    size (f n) ≤ b*(n+1) := by
  induction n with
  | zero => simpa using small
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have next := bound _ _ (h n (by omega))
    rw [Nat.mul_succ b (n+1)]
    omega

theorem fitted_collision [DecidableEq Q] {s : C} {R : C → C → Prop}
    (hn : ¬ ∃ t, TerminalAt R s t)
    {size : C → Nat} {b : Nat} (small : size s ≤ b)
    (bound : ∀ x y, R x y → size y ≤ size x + b)
    (p : List Q) (hp : ∀ a, a ∈ p) (d : Q → Q)
    (run : List (Row C) → Q → Q) (q : Q) :
    ∃ x y, Edge s R x y ∧ (∀ r ∈ x.data, fits size b r) ∧
      (∀ r ∈ y.data, fits size b r) ∧ readState d run q x = readState d run q y := by
  obtain ⟨a,u,lt,eq⟩ := uniform p hp d
  let n := u-a-3
  have nu : a+(n+3)=u := by unfold n; omega
  have ha : can R s n := Classical.byContradiction (fun h => hn (ofGap h))
  obtain ⟨f,h0,hf⟩ := toTrace ha
  have hd := sameBody f (n+3) 0 n
  simp only [Nat.zero_add] at hd
  have fit : ∀ r ∈ (⟨f 0,0,n+3⟩ : Row C)::batch f (n+3) 1 n, fits size b r := by
    intro r hr
    obtain ⟨j,_,hj,rfl⟩ := memBatch (f:=f) (w:=n+3) (i:=0) (n:=n+1) hr
    refine ⟨by simp; omega,?_⟩
    have w := widthBound bound f j (by simpa [h0] using small)
      (fun i hi => hf i (by omega))
    exact Nat.le_trans w (Nat.mul_le_mul_left b (by simp; omega))
  refine ⟨_,_, Edge.pack a a ⟨f 0,0,n+3⟩ ⟨f n,n,n+3⟩
    (batch f (n+3) 1 n) (batch f (n+3) 0 n) h0 rfl rfl
    (aligned f _ 0 n (by simpa using hf)),fit,?_,?_⟩
  · rw [hd] at fit
    exact fit
  · simp only [readState,hd,nu,show n+3+a=u by omega]
    rw [eq q,eq]
#print axioms fitted_collision
end History
