import Finite
namespace RevSchur
open Checks
variable {A : Type}

/-- A finite range admits an unbounded monochromatic subset of the naturals. -/
theorem unbounded (f : Nat → A) (l : List A) (h : ∀ n, f n ∈ l) :
    ∃ c ∈ l, ∀ k : Nat, ∃ n, k<n ∧ f n=c := by
  induction l generalizing f with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : ∀ k : Nat, ∃ n, k<n ∧ f n=a
    · exact ⟨a,List.mem_cons_self,ha⟩
    · have h' : ∃ k : Nat, ∀ n, k<n → f n ≠ a := by
        apply Classical.byContradiction; intro hp
        apply ha
        intro k
        apply Classical.byContradiction; intro hk
        exact hp ⟨k,fun n kn h => hk ⟨n,kn,h⟩⟩
      obtain ⟨k,hk⟩ := h'
      obtain ⟨c,hc,hu⟩ := ih (fun i => f (k+i+1)) (fun i =>
        (List.mem_cons.mp (h _)).resolve_left (hk _ (by omega)))
      refine ⟨c,List.mem_cons_of_mem _ hc,fun i => ?_⟩
      obtain ⟨n,hn,hf⟩ := hu i
      exact ⟨k+n+1,by omega,hf⟩

theorem triangle [DecidableEq A] (l : List A) (f : Nat → Nat → A)
    (h : ∀ i j, i<j → f i j ∈ l) :
    ∃ i j k, i<j ∧ j<k ∧ f i j=f j k ∧ f i j=f i k := by
  suffices hh : ∀ n : Nat, ∀ a : List A, a.length=n → ∀ v : Nat → Nat → A,
      (∀ i j, i<j → v i j ∈ a) →
      ∃ i j k, i<j ∧ j<k ∧ v i j=v j k ∧ v i j=v i k from hh _ l rfl f h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha v hv
    obtain ⟨c,hc,hc'⟩ := unbounded (fun j => v 0 (j+1)) a (fun i => hv 0 _ (by omega))
    let nextN := fun i => (Classical.choose (hc' i))+1
    have hn (i) : i < nextN i ∧ v 0 (nextN i)=c := by
      obtain ⟨h1,h2⟩ := Classical.choose_spec (hc' i)
      exact ⟨Nat.lt_succ_of_lt h1,h2⟩
    let g (i : Nat) := it nextN (i+1) 0
    have hg (i) : 0<g i ∧ v 0 (g i)=c := by
      exact ⟨Nat.zero_lt_of_lt (hn _).1,(hn _).2⟩
    have hm (i j) (hij : i<j) : g i<g j := by
      induction j with
      | zero => omega
      | succ j ij =>
        have gt : g j < g (j+1) := (hn _).1
        by_cases hi : i=j
        · exact hi.symm ▸ gt
        · exact Nat.lt_trans (ij (by omega)) gt
    by_cases hj : ∃ i j, i<j ∧ v (g i) (g j)=c
    · obtain ⟨i,j,hij,hv'⟩ := hj
      exact ⟨0,g i,g j,(hg i).1,hm i j hij,(hg i).2.trans hv'.symm,
        (hg i).2.trans (hg j).2.symm⟩
    · have lt : (a.erase c).length<n := by
        rw [List.length_erase_of_mem hc]
        have := List.length_pos_iff.mpr (show a≠[] by intro he; simp [he] at hc)
        omega
      obtain ⟨i,j,k,hij,hjk,h1,h2⟩ := ih _ lt (a.erase c) rfl (fun i j => v (g i) (g j))
        (fun i j hij => (List.mem_erase_of_ne (fun he => hj ⟨i,j,hij,he⟩)).mpr (hv _ _ (hm i j hij)))
      exact ⟨_,_,_,hm i j hij,hm j k hjk,h1,h2⟩

theorem schur [DecidableEq A] (l : List A) (f : Nat → A) (h : ∀ i, f i ∈ l) :
    ∃ a b, 0<a ∧ 0<b ∧ f a=f b ∧ f a=f (a+b) := by
  obtain ⟨i,j,k,hij,hjk,h₁,h₂⟩ := triangle l (fun i j => f (j-i)) (fun _ _ _ => h _)
  exact ⟨j-i,k-j,by omega,by omega,h₁,by rwa [show j-i+(k-j)=k-i by omega]⟩

theorem repeated (d : A → A) (a p : Nat) (h : ∀ x, it d a x = it d (a+p) x)
    (i : Nat) (x : A) : it d a x = it d (a+p*i) x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,it_add d (a+p*i),←ih]
    exact (h x).trans (it_add d a p x)

theorem periodic [DecidableEq A] (l : List A) (h : ∀ x, x∈l) (d : A → A) :
    ∃ a p, 0<p ∧ ∀ i x, it d a x = it d (a+p*i) x := by
  obtain ⟨a,b,hb,he⟩ := uniform l h d
  exact ⟨a,b-a,by omega,repeated d a (b-a) (by rwa [show a+(b-a)=b by omega])⟩

theorem double [DecidableEq A] (l : List A) (h : ∀ x, x∈l) (d : A → A) :
    ∃ i, ∀ x, it d (2*i+1) x = it d i x := by
  obtain ⟨a,p,hp,r⟩ := periodic l h d
  have hi : p*(a+1)≥a+1 := Nat.le_mul_of_pos_left _ hp
  -- Choose i+1 a multiple of p and i beyond the preperiod.
  let k := p*(a+1)-1
  have hk : a ≤ k := by unfold k; omega
  refine ⟨k,fun x => ?_⟩
  have hh := congrArg (it d (k-a)) (r (a+1) x)
  rw [←it_add,←it_add,show a+(k-a)=k by omega,
    show a+p*(a+1)+(k-a)=2*k+1 by unfold k; omega] at hh
  exact hh.symm

#print axioms schur
#print axioms periodic
#print axioms double
end RevSchur
