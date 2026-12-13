import GapLive
namespace Gap.Mark
open Machines
variable {A : Type} (m : Mark A) (a : Table A)

def tick (s : m.Pool) (x : A) : m.Pool :=
  (m.d.step s.1 x, fun i =>
    if i = m.alloc a s.2 then some (m.d.step (m.mark s.1) x, x)
    else (s.2 i).map (fun t => (m.d.step t.1 x,t.2)))

def run (u : List A) := u.foldl (m.tick a) m.empty

theorem increment (s : m.Pool) (x : A) (z : List A) :
    m.labels.countP (m.hits (m.tick a s x).2 z) ≤
    m.labels.countP (m.hits s.2 (x::z)) + (m.valid s.1 (x::z)).toNat := by
  let f := fun i => decide (i = m.alloc a s.2) && m.valid s.1 (x::z)
  have h : ∀ i, m.hits (m.tick a s x).2 z i = true →
      m.hits s.2 (x::z) i = true ∨ f i = true := by
    intro i
    simp only [tick,hits]
    by_cases he : i = m.alloc a s.2
    · rw [if_pos he]
      intro H
      right
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true he,H⟩
    · rw [if_neg he]
      intro H
      left
      cases he' : s.2 i <;> rw [he'] at H <;> exact H
  have hf : m.labels.countP f ≤ (m.valid s.1 (x::z)).toNat := by
    unfold f
    cases m.valid s.1 (x::z)
    · simp
    · simpa using single m.labels (m.alloc a s.2) (distinct_range _)
  exact Nat.le_trans (union_bound _ _ _ _ h) (Nat.add_le_add_left hf _)

theorem budget (s : m.Pool) (u z : List A) :
    m.labels.countP (m.hits (u.foldl (m.tick a) s).2 z) +
       m.count (u.foldl (m.tick a) s).1 z ≤
    m.labels.countP (m.hits s.2 (u++z)) + m.count s.1 (u++z) := by
  induction u generalizing s with
  | nil => exact Nat.le_refl _
  | cons x u ih =>
    rw [List.foldl_cons,List.cons_append,count_cons]
    apply Nat.le_trans (ih (m.tick a s x))
    have h := m.increment a s x (u++z)
    change _ + m.count (m.d.step s.1 x) (u++z) ≤ _
    omega

theorem run_free (hb : m.Bdd m.cap) (u : List A) :
    m.occupied a (m.run a u).2 (m.alloc a (m.run a u).2) = false := by
  apply m.free
  intro z
  have h := m.budget a m.empty u z
  have h0 : m.labels.countP (m.hits m.empty.2 (u++z)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i _; simp [empty,hits]
  rw [h0,Nat.zero_add] at h
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans h (hb _))

theorem first (u : List A) :
    (m.run a u).1 = u.foldl m.d.step m.d.init := by
  have gen (s : m.Pool) : (u.foldl (m.tick a) s).1 = u.foldl m.d.step s.1 := by
    induction u generalizing s with
    | nil => rfl
    | cons x u ih => exact ih (m.tick a s x)
  exact gen _

def colorAt (s : m.Pool) (i : m.Idx) : Option A :=
  if m.occupied a s.2 i then (s.2 i).map Prod.snd else none

theorem keep (hb : m.Bdd m.cap) (v u : List A) (i : m.Idx) (x : A) (p : m.S)
    (h : (m.run a u).2 i = some (p,x)) (hv : m.suffix v p = true) :
    m.colorAt a (m.run a (u++v)) i = some x := by
  induction v generalizing u p with
  | nil =>
    have ho : m.occupied a (m.run a u).2 i = true := by
      rw [occupied,h]; exact (m.live_ok a _).mpr ⟨[],hv⟩
    simp [colorAt,ho,h]
  | cons y v ih =>
    have ne : i ≠ m.alloc a (m.run a u).2 := by
      intro he
      have hh := m.run_free a hb u
      rw [←he,occupied,h] at hh
      exact Bool.noConfusion (hh.symm.trans ((m.live_ok a p).mpr ⟨y::v,hv⟩))
    rw [show u++y::v = (u++[y])++v by simp]
    refine ih (u++[y]) (m.d.step p y) ?_ hv
    have eq : m.run a (u++[y]) = m.tick a (m.run a u) y := by simp [run]
    rw [eq]; simp only [tick,if_neg ne,h]; rfl

theorem marked (hb : m.Bdd m.cap) (u : List A) (x : A) (v : List A)
    (h : m.valid (u.foldl m.d.step m.d.init) (x::v) = true) :
    m.colorAt a (m.run a (u++x::v)) (m.alloc a (m.run a u).2) = some x := by
  rw [show u++x::v = (u++[x])++v by simp]
  rw [←m.first a u] at h
  refine m.keep a hb v (u++[x]) _ x (m.d.step (m.mark (m.run a u).1) x) ?_ h
  have eq : m.run a (u++[x]) = m.tick a (m.run a u) x := by simp [run]
  rw [eq]; simp [tick]

theorem terminal (hb : m.Bdd m.cap) (u : List A) :
    m.colorAt a (m.run a u) (m.alloc a (m.run a u).2) = none := by
  simp [colorAt,m.run_free a hb]

def banks : Table m.Pool :=
  Machines.prod m.d.tab
    (trackTable (optionTable (Machines.prod m.d.tab a)) (m.q * m.cap + 1))

end Gap.Mark
