import CliqueDecision
import StandardHalting

namespace BCLSize
open Machines

def limB (v e k : Nat) := (2 * 2^k) * (v^k * (e*2+1)^(k*k))

theorem pow_prim : Primrec₂ (fun (x n : Nat) => x^n) := by
  have h : Primrec (fun s : Nat × Nat × Nat => s.2.2 * s.1) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hh := Primrec.nat_rec (Primrec.const 1) h.to₂
  apply Primrec₂.of_eq hh
  intro x n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    simp only [Nat.rec,ih]

theorem limB_prim : Primrec (fun p : Nat × Nat × Nat => limB p.1 p.2.1 p.2.2) := by
  have hv : Primrec (fun p : Nat × Nat × Nat => p.1) := Primrec.fst
  have he : Primrec (fun p : Nat × Nat × Nat => p.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun p : Nat × Nat × Nat => p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (pow_prim.comp (Primrec.const 2) hk))
    (Primrec.nat_mul.comp (pow_prim.comp hv hk) (pow_prim.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp he (Primrec.const 2))) (Primrec.nat_mul.comp hk hk)))

variable {A B : Type}

theorem flat_const (l : List A) (f : A → List B) (m : Nat) (h : ∀ x, (f x).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem flat_bound {B : Type u} (l : List A) (f : A → List B) (m : Nat) (h : ∀ x, (f x).length ≤ m) :
    (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h x)

theorem prod_size (a : Table A) (b : Table B) :
    (Machines.prod a b).values.length = a.values.length * b.values.length := by
  unfold Machines.prod
  simp only
  exact flat_const _ _ _ (fun _ => List.length_map _)

theorem track_size (a : Table A) (k : Nat) :
    (trackTable a k).values.length = a.values.length ^ k := by
  induction k with
  | zero => simp [trackTable]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm,← ih]
    simp only [trackTable]
    exact flat_const _ _ _ (fun _ => List.length_map _)

theorem conj_size (d e : DFA A) :
    (conj d e).tab.values.length = d.tab.values.length * e.tab.values.length :=
  prod_size _ _

theorem many_size (l : List (DFA A)) (m : Nat) (h : ∀ d ∈ l, d.tab.values.length ≤ m) :
    (conjAll l).tab.values.length ≤ m ^ l.length := by
  induction l with
  | nil => simp [conjAll, universal]
  | cons d ds ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    change (conj d (conjAll ds)).tab.values.length ≤ _
    rw [conj_size]
    exact Nat.mul_le_mul (h d (by simp)) (ih (fun e he => h e (by simp [he])))

theorem clique_size (a : Table Bool) (v : DFA Bool) (e : DFA (Option Bool × Option Bool))
    (k : Nat) : (cliqueDFA a v e k).tab.values.length ≤ limB v.tab.values.length e.tab.values.length k := by
  unfold cliqueDFA limB
  rw [conj_size,conj_size]
  refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
  · simp only [legalDFA, prod_size, track_size]
    exact le_rfl
  · let L := (List.finRange k).map (fun i => skip (fun c : Col Bool k => c i) v)
    have hL : L.length = k := by simp [L]
    refine Nat.le_trans (many_size L v.tab.values.length ?_) (by rw [hL])
    intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact le_rfl
  · let f : Fin k → List (DFA (Col Bool k)) := fun i =>
      ((List.finRange k).filter fun j => decide (i < j)).map fun j =>
        skip (pairCol i j) (conj e (diffDFA a))
    let L := (List.finRange k).flatMap f
    have hL : L.length ≤ k * k := by
      have hF : ∀ i, (f i).length ≤ k := by
        intro i
        unfold f
        rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hh := flat_bound (List.finRange k) f k hF
      rw [List.length_finRange] at hh
      exact hh
    refine Nat.le_trans (many_size L (e.tab.values.length*2+1) ?_)
      (Nat.pow_le_pow_right (Nat.succ_pos _) hL)
    intro d hd
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    change (conj e (diffDFA a)).tab.values.length ≤ _
    rw [conj_size]
    exact Nat.le_succ _

theorem lim (a : Table Bool) (v : DFA Bool) (e : DFA (Option Bool × Option Bool)) (k : Nat) :
    (∃ ws : Fin k → List Bool, tupleClique v e ws) →
    ∃ ws : Fin k → List Bool, tupleClique v e ws ∧
      ∀ i, (ws i).length ≤ limB v.tab.values.length e.tab.values.length k := by
  rintro ⟨ws,hw⟩
  obtain ⟨cs,hl,he⟩ := realizeConvolution ws
  have ha := (cliqueDFA_correct a v e k cs).mpr ⟨hl,he.symm ▸ hw⟩
  obtain ⟨s,hs,hb⟩ := short_word _ _ ha
  refine ⟨row s, ((cliqueDFA_correct a v e k s).mp hs).2, fun i => ?_⟩
  exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_trans hb.le (clique_size a v e k))

#print axioms limB_prim
#print axioms lim
end BCLSize
