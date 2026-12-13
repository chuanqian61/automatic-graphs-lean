import Slots

namespace FibSlots
open Slots
variable {C : Type} {R : C → C → Prop} {a b : C} {l r : Nat}

def full (w : Nat) (c : C) : Row C := ⟨w, [⟨0,w⟩], fun _ => c⟩

def pad (x : Row C) : Row C := { x with width := x.width+1 }

def join (l r : Nat) (x y : Row C) : Row C :=
  ⟨l+r, x.blocks ++ y.blocks.map (shift l),
    fun t => if t < l then x.atSlot t else y.atSlot (t-l)⟩

def Valid (w : Nat) (a : C) (x : Row C) : Prop :=
  x.width=w ∧ Shape x ∧ Seed (fun c => c=a) x

theorem fullValid (h : 0 < l) : Valid l a (full l a) := by
  simp [Valid,full,Shape,Seed,h]

theorem padValid {x : Row C} (hx : Valid l a x) : Valid (l+1) a (pad x) := by
  refine ⟨by simp [pad,hx.1],⟨?_, hx.2.1.2⟩,hx.2.2⟩
  intro d hd
  exact ⟨(hx.2.1.1 _ hd).1, Nat.le_succ_of_le (hx.2.1.1 _ hd).2⟩

theorem joinValid {x y : Row C} (hx : Valid l a x)
    (hy : y.width = r ∧ Shape y) : Valid (l+r) a (join l r x y) := by
  have wx := hx.1
  have wy := hy.1
  refine ⟨rfl,⟨?_,?_⟩,?_⟩
  · intro d hd
    change d.l < d.r ∧ d.r ≤ l+r
    rcases List.mem_append.mp hd with hd | hd
    · have := hx.2.1.1 d hd
      omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      have := hy.2.1 u hu
      simp only [shift]
      omega
  · apply List.pairwise_append.mpr
    refine ⟨hx.2.1.2, hy.2.2.map (shift l) (fun u v h => Nat.add_le_add_right h l), ?_⟩
    intro u hu v hv
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
    have := hx.2.1.1 u hu
    simp only [shift]
    omega
  · obtain ⟨u,hu,ha⟩ := hx.2.2
    refine ⟨u,List.mem_append_left _ hu,?_⟩
    intro t ht
    have hr := (hx.2.1.1 u hu).2
    have lt : t < l := by unfold inside at ht; omega
    simpa [join,lt] using ha t ht

theorem padLinks {x y : Row C} (h : Links R x y) :
    Links R (pad x) (pad y) := ⟨congrArg Nat.succ h.1,h.2⟩

theorem fullPadLinks {y : Row C} (hy : Valid r b y) (hab : R a b) :
    Links R (full (r+1) a) (pad y) := by
  refine ⟨by simp [full,pad,hy.1],?_⟩
  intro d hd
  simp only [full,List.mem_singleton] at hd
  subst d
  obtain ⟨e,he,ha⟩ := hy.2.2
  have h1 := (hy.2.1.1 e he).2
  have h2 := hy.1
  refine ⟨e,he, Nat.zero_le _, by change e.r ≤ r+1; omega, by simp [span]; omega, ?_⟩
  intro t ht
  simpa [full,pad,ha t ht] using hab

theorem joinLinks {x x' y y' : Row C}
    (hs : Shape x) (hw : x.width = l)
    (h : Links R x y) (h' : Links R x' y') :
    Links R (join l r x x') (join l r y y') :=
  ⟨rfl,(linksFork hs hw h h').2⟩

theorem topRight {x : Row C} (hl : 0 < l) (hab : R a b) :
    Links R (full (l+r) a) (join l r x (full r b)) := by
  refine ⟨rfl,?_⟩
  intro d hd
  simp only [full,List.mem_singleton] at hd
  subst d
  refine ⟨shift l ⟨0,r⟩, List.mem_append_right _ (by simp [full]), ?_,?_,?_,?_⟩
  · simp [shift]
  · simp [shift,Nat.add_comm]
  · simp [shift,span]; omega
  · intro t ht
    simp [inside,shift] at ht
    have nt : ¬ t < l := by omega
    simpa [full,join,nt] using hab

theorem topLeft {x y : Row C} (h : Links R (full l a) x) :
    Links R (full (l+r) a) (join l r x y) := by
  refine ⟨rfl,?_⟩
  intro d hd
  simp only [full,List.mem_singleton] at hd
  subst d
  obtain ⟨e,he,hl,hr,hs,ha⟩ := h.2 ⟨0,l⟩ (by simp [full])
  change e.r ≤ l at hr
  refine ⟨e,List.mem_append_left _ he,hl,by change e.r ≤ l+r; omega,by simp [span] at hs ⊢; omega,?_⟩
  intro t ht
  have lt : t < l := by unfold inside at ht; omega
  simpa [full,join,lt] using ha t ht

def cap : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => cap (n+1) + (cap n + 1)

theorem positive (n : Nat) : 0 < cap (n+1) := by
  cases n with
  | zero => decide
  | succ n => rw [cap]; omega

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

theorem twoStep {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ n, motive n → motive (n+1) → motive (n+2)) (n : Nat) : motive n := by
  suffices h : motive n ∧ motive (n+1) from h.1
  induction n with
  | zero => exact ⟨zero, one⟩
  | succ n ih => exact ⟨ih.2,more n ih.1 ih.2⟩

theorem capFib (n : Nat) : cap n + 1 = fib (n+2) := by
  induction n using twoStep with
  | zero | one => decide
  | more n ih ih' =>
    rw [cap, fib]
    change cap (n+1) + 1 = fib (n+2+1) at ih'
    omega

theorem smaller (n : Nat) : cap n < 2^n := by
  induction n using twoStep with
  | zero | one => decide
  | more n ih ih' =>
    rw [cap, Nat.pow_succ, Nat.pow_succ]
    rw [Nat.pow_succ] at ih'
    omega

def tailRows (w : Nat) (c : C) (q : Nat → Row C) : Nat → Row C
  | 0 => full (w+1) c
  | j+1 => pad (q j)

def combined (l r : Nat) (a : C) (x y : Nat → Row C) : Nat → Row C
  | 0 => full (l+r) a
  | j+1 => join l r (x j) (y j)

def Built (R : C → C → Prop) (f : Nat → C) (n : Nat) (x : Nat → Row C) : Prop :=
  (0 < n → x 0 = full (cap n) (f 0)) ∧
  (∀ i, i<n → Valid (cap n) (f 0) (x i)) ∧
  (∀ i j, i<j → j<n → Links R (x i) (x j)) ∧
  (∀ i, i<n → ∀ t, ∃ d, d<n ∧ (x i).atSlot t = f d)

theorem make (f : Nat → C) (n : Nat)
    (h : ∀ i, i+1<n → R (f i) (f (i+1))) : ∃ x, Built R f n x := by
  induction n using twoStep generalizing f with
  | zero =>
    exact ⟨fun _ => full 0 (f 0),by simp [Built]⟩
  | one =>
    refine ⟨fun _ => full 1 (f 0),fun _ => rfl, fun _ _ => fullValid (by decide), ?_, ?_⟩
    · intro i j ij hj; omega
    · exact fun _ _ _ => ⟨0,by decide,rfl⟩
  | more n ih ih' =>
    obtain ⟨x,hx,hv,he,hc⟩ := ih' f (fun i hi => h i (by omega))
    obtain ⟨y,_,hw,hg,hd⟩ := ih (fun k => f (k+2)) (fun i hi => h (i+2) (by omega))
    let q := tailRows (cap n) (f 1) y
    have qv : ∀ i, i<n+1 → (q i).width = cap n+1 ∧ Shape (q i) := by
      intro i hi
      cases i with
      | zero => exact ⟨rfl, (fullValid (a:=f 1) (l:=cap n+1) (by omega)).2.1⟩
      | succ i =>
        have hs := padValid (hw i (by omega))
        exact ⟨hs.1, hs.2.1⟩
    have qe : ∀ i j, i<j → j<n+1 → Links R (q i) (q j) := by
      intro i j ij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact fullPadLinks (hw j (by omega)) (h 1 (by omega))
        | succ i => exact padLinks (hg i j (by omega) (by omega))
    refine ⟨combined (cap (n+1)) (cap n+1) (f 0) x q, fun _ => ?_, ?_, ?_, ?_⟩
    · rw [cap]; rfl
    · intro i hi
      cases i with
      | zero =>
        have hp := positive (n+1)
        rw [cap] at hp ⊢
        exact fullValid hp
      | succ i =>
        rw [cap]
        exact joinValid (hv i (by omega)) (qv i (by omega))
    · intro i j ij hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          cases j with
          | zero => exact topRight (positive n) (h 0 (by omega))
          | succ j =>
            have hp := he 0 (j+1) (by omega) (by omega)
            rw [hx (by omega)] at hp
            exact topLeft hp
        | succ i =>
          have hit := hv i (by omega)
          exact joinLinks hit.2.1 hit.1 (he i j (by omega) (by omega))
            (qe i j (by omega) (by omega))
    · intro i hi t
      cases i with
      | zero => exact ⟨0,by omega,rfl⟩
      | succ i =>
        simp only [combined,join]
        split
        · obtain ⟨d,hl,heq⟩ := hc i (by omega) t
          exact ⟨d,by omega,heq⟩
        · cases i with
          | zero => exact ⟨1,by omega,rfl⟩
          | succ i =>
            obtain ⟨d,hl,heq⟩ := hd i (by omega) (t-cap (n+1))
            exact ⟨d+2,by omega,heq⟩

theorem fibClique (f : Nat → C) (n : Nat) (I : C → Prop) (hi : I (f 0))
    (h : ∀ i, i+1<n → R (f i) (f (i+1))) :
    ∃ xs : List (Row C), xs.length = n ∧
    (∀ x ∈ xs, Legal I x ∧ x.width+1=fib (n+2) ∧ x.width < 2^n ∧
      ∀ t, ∃ d, d<n ∧ x.atSlot t = f d) ∧ xs.Pairwise (Links R) := by
  obtain ⟨x,_,hv,he,hc⟩ := make f n h
  refine ⟨(List.range n).map x,by simp,?_,?_⟩
  · intro z hz
    obtain ⟨i,hm,rfl⟩ := List.mem_map.mp hz
    have hid := List.mem_range.mp hm
    obtain ⟨hw,hx,b,hb,hseed⟩ := hv i hid
    refine ⟨⟨hx,b,hb,fun t ht => (hseed t ht).symm ▸ hi⟩,?_,?_, hc i hid⟩
    · rw [hw,capFib]
    · rw [hw]; exact smaller n
  · rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j h1 h2 hij
    simp only [List.getElem_range]
    exact he i j hij (by simpa using h2)

#print axioms fibClique
end FibSlots
