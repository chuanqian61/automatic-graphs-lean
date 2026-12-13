import GapGraph
namespace Gap
open Machines
variable {A : Type}
namespace Mark
variable (m : Mark A)

def places (p : m.S) (x : List A) : List Nat :=
  let rest := match x with
    | [] => []
    | a::z => (places (m.d.step p a) z).map Nat.succ
  if m.valid p x then 0::rest else rest

theorem places_len (p : m.S) (x : List A) : (m.places p x).length = m.count p x := by
  induction x generalizing p with
  | nil => rw [places,count_nil]; cases m.valid p [] <;> rfl
  | cons a z ih =>
    rw [places,count_cons]; cases m.valid p (a::z) <;> simp [ih]

theorem places_nd (p : m.S) (x : List A) : (m.places p x).Nodup := by
  induction x generalizing p with
  | nil => rw [places]; split <;> simp
  | cons a z ih =>
    have h : ((m.places (m.d.step p a) z).map Nat.succ).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact (ih _).imp (fun t e => t (Nat.succ.inj e))
    rw [places]; split
    · exact List.nodup_cons.mpr ⟨by simp,h⟩
    · exact h

theorem places_mem (p : m.S) (x : List A) (i : Nat) :
    i ∈ m.places p x ↔
      ∃ u s, x = u++s ∧ u.length = i ∧ m.valid (u.foldl m.d.step p) s = true := by
  induction x generalizing p i with
  | nil =>
    constructor
    · intro h
      rw [places] at h
      split at h
      · rename_i e
        simp at h; exact ⟨[],[],rfl,h.symm,e⟩
      · contradiction
    · rintro ⟨u,s,h,rfl,hv⟩
      have h' := List.append_eq_nil_iff.mp h.symm
      obtain ⟨rfl,rfl⟩ := h'
      change m.valid p [] = true at hv
      rw [places]; simp [hv]
  | cons a z ih =>
    cases i with
    | zero =>
      have h : 0 ∈ m.places p (a::z) ↔ m.valid p (a::z) = true := by
        rw [places]; cases m.valid p (a::z) <;> simp
      rw [h]
      constructor
      · intro hv; exact ⟨[],a::z,rfl,rfl,hv⟩
      · rintro ⟨u,s,eq,l,hv⟩
        have u0 := List.length_eq_zero_iff.mp l
        subst u
        simp at eq
        subst s
        exact hv
    | succ i =>
      have step : i+1 ∈ m.places p (a::z) ↔ i ∈ m.places (m.d.step p a) z := by
        rw [places]; split <;> simp
      rw [step,ih]
      constructor
      · rintro ⟨u,s,h,l,r⟩
        exact ⟨a::u,s,by simp [h],by simp [l],r⟩
      · rintro ⟨u,s,h,l,r⟩
        cases u with
        | nil => contradiction
        | cons b t =>
          simp only [List.cons_append,List.cons.injEq] at h
          obtain ⟨rfl,hh⟩ := h
          exact ⟨t,s,hh,Nat.succ.inj l,r⟩

end Mark

def Different (v : DFA A) (e : DFA (PadPair A)) (x : List A) (i : Nat) :=
  ∃ u s t, x = u++s ∧ u.length = i ∧ s.head? ≠ t.head? ∧
    acc v x ∧ acc v (u++t) ∧ acc e (zipPad x (u++t))

def WithinK (v : DFA A) (e : DFA (PadPair A)) (k : Nat) :=
  ∀ x, ∃ l : List Nat, l.length ≤ k ∧ ∀ i, Different v e x i → i ∈ l

theorem firstDiff_places (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (x : List A) (i : Nat) :
    let m := graphMark a (within v e)
    i ∈ m.places m.d.init x ↔ Different v e x i := by
  let m := graphMark a (within v e)
  change i ∈ m.places m.d.init x ↔ _
  rw [Mark.places_mem]
  constructor
  · rintro ⟨u,s,rfl,h,hv⟩
    obtain ⟨t,he,ne⟩ := (graphMark_ok a (within v e) u s).mp hv
    exact ⟨u,s,t,rfl,h,ne,(within_zip _ _ _ _).mp he⟩
  · rintro ⟨u,s,t,rfl,h,ne,he⟩
    exact ⟨u,s,rfl,h,(graphMark_ok a (within v e) u s).mpr ⟨t,(within_zip _ _ _ _).mpr he,ne⟩⟩

theorem exact_k (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (k : Nat) :
    (graphMark a (within v e)).Bdd k ↔ WithinK v e k := by
  let m := graphMark a (within v e)
  constructor
  · intro h x
    exact ⟨m.places m.d.init x, by rw [Mark.places_len]; exact h x,
      fun i g => (firstDiff_places a v e x i).mpr g⟩
  · intro h x
    obtain ⟨l,hl,all⟩ := h x
    have b := Checks.pigeonBound (p:=l) (m.places_nd m.d.init x)
      (fun i hi => all i ((firstDiff_places a v e x i).mp hi))
    rw [Mark.places_len] at b
    exact Nat.le_trans b hl

theorem decide_bounded (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    (graphMark a (within v e)).bounded a = true ↔ ∃ k, WithinK v e k := by
  rw [Mark.bounded_ok]
  exact exists_congr (exact_k a v e)

theorem numeric_bound (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (k : Nat)
    (h : WithinK v e k) : WithinK v e (graphMark a (within v e)).cap :=
  (exact_k a v e _).mp (Mark.compress _ k ((exact_k a v e k).mpr h))

end Gap
