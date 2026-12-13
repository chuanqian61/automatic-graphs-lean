import Std
namespace Checks
variable {A B : Type}
theorem pigeonBound [DecidableEq A] {l p : List A} (h : l.Nodup)
    (hs : ∀ a ∈ l, a ∈ p) : l.length ≤ p.length := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    have hm := hs a (by simp)
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    have hh := ih (p := p.erase a) hd (by
      intro x hx
      have ne : x ≠ a := by intro e; subst x; exact hn hx
      exact (List.mem_erase_of_ne ne).mpr (hs x (by simp [hx])))
    rw [List.length_erase_of_mem hm] at hh
    have : p ≠ [] := by intro e; simp [e] at hm
    have : 0 < p.length := List.length_pos_iff.mpr this
    simp; omega

theorem repeatOn [DecidableEq A] (p : List A) (f : Nat → A) (hf : ∀ i, f i ∈ p) :
    ∃ i j, i < j ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have hd : ((List.range (p.length+1)).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (by intro a b hab he; exact h ⟨a,b,hab,he⟩)
  have hh := pigeonBound (p:=p) hd (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact hf i)
  simp at hh; omega

def vectors (p : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => p.flatMap fun a => (vectors p n).map (a :: ·)

theorem vec_mem {p : List A} {l : List B} (f : B → A) (hf : ∀ i, f i ∈ p) :
    l.map f ∈ vectors p l.length := by
  induction l with
  | nil => simp [vectors]
  | cons b l ih =>
    simp only [List.length_cons, vectors, List.map_cons]
    exact List.mem_flatMap.mpr ⟨f b,hf b,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem vec_len (p : List A) (n : Nat) : (vectors p n).length = p.length ^ n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors,Nat.pow_succ,← ih]
    generalize vectors p n = v
    clear ih
    induction p with
    | nil => simp
    | cons a p h =>
      simp [List.flatMap_cons,h,Nat.mul_succ,Nat.add_comm]

def it (d : A → A) : Nat → A → A
 | 0 => id
 | n+1 => fun a => d (it d n a)

theorem it_add (d : A → A) (i j : Nat) (a : A) :
    it d (i+j) a = it d j (it d i a) := by
  induction j with
  | zero => rfl
  | succ j h => exact congrArg d h

theorem uniform [DecidableEq A] (p : List A) (hp : ∀ a, a ∈ p) (d : A → A) :
    ∃ a b, a+3 < b ∧ ∀ s, it d a s = it d b s := by
  obtain ⟨i,j,lt,h⟩ := repeatOn (vectors p p.length)
    (fun i => p.map (it d (4*i))) (fun i => vec_mem _ (fun _ => hp _))
  exact ⟨4*i,4*j,by omega,fun s => List.map_inj_left.mp h s (hp s)⟩

def ShiftAdj (u v : Nat × Nat) : Prop := u.2 = v.1 ∨ v.2 = u.1
theorem shift_triangle_free (u v w : Nat × Nat)
    (hu : u.1 < u.2) (hv : v.1 < v.2) (hw : w.1 < w.2)
    (huv : ShiftAdj u v) (hvw : ShiftAdj v w) (hwu : ShiftAdj w u) : False := by
  unfold ShiftAdj at *
  omega

theorem shift_bound (p : List A) (hp : ∀ a, a ∈ p)
    (N : Nat) (c : Nat → Nat → A)
    (h : ∀ i j k, i < j → j < k → k < N → c i j ≠ c j k) :
    N ≤ 2^p.length := by
  classical
  let s := fun i a => decide (∃ j, i < j ∧ j < N ∧ c i j = a)
  let code := fun i => p.map (s i)
  have hd : ((List.range N).map code).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.getElem_range]
    simp only [List.length_range] at hj
    intro eq
    have same : s i (c i j) = s j (c i j) := List.map_inj_left.mp eq _ (hp _)
    have left : s i (c i j) = true := by
      apply decide_eq_true
      exact ⟨j,lt,hj,rfl⟩
    rw [same] at left
    obtain ⟨k,hk,hn,he⟩ := of_decide_eq_true left
    exact h i j k lt hk hn he.symm
  have hl := pigeonBound (p:=vectors [true,false] p.length) hd (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact vec_mem (s i) (by intro u; cases s i u <;> simp))
  simpa [vec_len] using hl

theorem shrink_bound (m : Nat → Nat) (n : Nat)
    (hstep : ∀ i, i < n → 2 * m (i+1) + 3 ≤ m i)
    (hlast : 1 ≤ m n) : 2 ^ (n+2) ≤ m 0 + 3 := by
  induction n generalizing m with
  | zero => simp; omega
  | succ n ih =>
    have ht : 2 ^ (n + 2) ≤ m 1 + 3 :=
      ih (fun i => m (i + 1)) (fun i hi => hstep (i+1) (by omega)) hlast
    have h0 : 2 * m 1 + 3 ≤ m 0 := hstep 0 (by omega)
    rw [show n+1+2=n+2+1 by omega,Nat.pow_succ]
    omega
#print axioms shift_bound
#print axioms uniform
end Checks
