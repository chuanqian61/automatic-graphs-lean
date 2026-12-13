import RevHalt
import ForestGeometry
import Mathlib.Data.Nat.Find
import FCFIN

namespace RevTape
open RawDegree
open ForestWalk (Path NoTurn TreeLike)
variable {X Q G : Type}

/-- A functional direction with a unit decrease in grade has no
nonbacktracking local maximum. This is stronger than generic acyclicity. -/
theorem unit_up {D : X → X → Prop} (g : X → Nat)
    (functional : ∀ x y z, D x y → D x z → y=z)
    (step : ∀ x y, D x y → g x = g y+1)
    {p : Nat → X} {k : Nat}
    (edges : Path (fun x y => D x y ∨ D y x) p k) (clean : NoTurn p k)
    {i : Nat} (hi : i+1<k) (up : g (p i)<g (p (i+1))) :
    g (p (i+1)) < g (p (i+2)) := by
  have first : D (p (i+1)) (p i) := by
    rcases edges i (by omega) with h|h
    · have hh := step _ _ h; omega
    · exact h
  rcases edges (i+1) hi with h|h
  · exact False.elim (clean i (by omega) (functional _ _ _ first h))
  · have hh := step _ _ h
    change g (p (i+2)) = g (p (i+1))+1 at hh
    omega

theorem unit_pieces {D : X → X → Prop} (g : X → Nat)
    (functional : ∀ x y z, D x y → D x z → y=z)
    (step : ∀ x y, D x y → g x = g y+1)
    {p : Nat → X} {k : Nat}
    (edges : Path (fun x y => D x y ∨ D y x) p k) (clean : NoTurn p k) :
    ∃ t≤k, (∀ i≤t, g (p 0) = g (p i)+i) ∧
      (∀ i, t≤i → i≤k → g (p i) = g (p t)+(i-t)) := by
  classical
  let A (i : Nat) := i<k ∧ g (p i)<g (p (i+1))
  let t := if h : ∃ i, A i then Nat.find h else k
  have ht : t≤k := by
    dsimp [t]; split
    · rename_i h; exact Nat.le_of_lt (Nat.find_spec h).1
    · omega
  have down (i : Nat) (hi : i<t) : g (p i)=g (p (i+1))+1 := by
    rcases edges i (by omega) with h|h
    · exact step _ _ h
    have ha : A i := ⟨by omega, by have := step _ _ h; omega⟩
    have he : ∃ j, A j := ⟨i,ha⟩
    have tfind : t=Nat.find he := dif_pos he
    rw [tfind] at hi
    exact False.elim ((Nat.not_le_of_lt hi) (Nat.find_min' he ha))
  have up (i : Nat) (hi : t≤i) (hj : i<k) : g (p i)<g (p (i+1)) := by
    induction i with
    | zero =>
      have he : ∃ j, A j := by
        by_cases hn : ∃ j, A j
        · exact hn
        · exfalso
          have heq : t=k := dif_neg hn
          omega
      have hfind : t = Nat.find he := dif_pos he
      have h0 : Nat.find he=0 := by omega
      simpa [h0] using (Nat.find_spec he).2
    | succ i ih =>
      by_cases heq : t=i+1
      · have he : ∃ j, A j := by
          by_cases hn : ∃ j, A j
          · exact hn
          · have he' : t=k := dif_neg hn
            omega
        have hfind : t = Nat.find he := dif_pos he
        have hs : Nat.find he=i+1 := by omega
        simpa [hs] using (Nat.find_spec he).2
      · exact unit_up g functional step edges clean hj (ih (by omega) (by omega))
  refine ⟨t,ht,?_,?_⟩
  · intro i hi
    induction i with
    | zero => simp
    | succ i ih => have h := down i (by omega); have hh := ih (by omega); omega
  · intro i hi hj
    induction i with
    | zero =>
      have hz : t=0 := by omega
      simp [hz]
    | succ i ih =>
      by_cases h : t=i+1
      · simp [h]
      · have ha := up i (by omega) (by omega)
        have hb : D (p (i+1)) (p i) := by
          rcases edges i (by omega) with hb|hb
          · have hh := step _ _ hb; omega
          · exact hb
        have hh := step _ _ hb
        have hg := ih (by omega) (by omega)
        omega

theorem unit_tree {D : X → X → Prop} (g : X → Nat)
    (functional : ∀ x y z, D x y → D x z → y=z)
    (step : ∀ x y, D x y → g x = g y+1) :
    TreeLike (fun x y => D x y ∨ D y x) := by
  refine ⟨fun _ _ h => h.symm, ?_,?_⟩
  · intro x h
    rcases h with h|h <;> have hh := step x x h <;> omega
  · intro p k hk edges cycle distinct
    have clean : NoTurn p k := by
      intro i hi
      by_cases he : i+2=k
      · have hi' : 0<i := by omega
        intro h; exact distinct 0 i hi' (by omega) (cycle.trans (he ▸ h.symm))
      · exact distinct _ _ (by omega) (by omega)
    obtain ⟨t,ht,hd,hu⟩ := unit_pieces g functional step edges clean
    have hcycle := congrArg g cycle
    have hdt := hd t (Nat.le_refl _)
    have huk := hu k ht (Nat.le_refl _)
    have hpos : 0<t := by omega
    have hlast : t≤k-1 := by omega
    have front : D (p 0) (p 1) := by
      have h1 := hd 1 hpos
      rcases edges 0 (by omega) with h|h
      · exact h
      · have h2 := step _ _ h
        change g (p 0) = g (p 1) + 1 at h1
        change g (p 1) = g (p 0) + 1 at h2
        omega
    have rear : D (p 0) (p (k-1)) := by
      have h1 := hu (k-1) hlast (by omega)
      have h2 : k-1+1=k := by omega
      have e := edges (k-1) (by omega)
      rw [h2,←cycle] at e
      rcases e with h|h
      · have h3 := step _ _ h; omega
      · exact h
    exact distinct 1 (k-1) (by omega) (by omega) (functional _ _ _ front rear)

private theorem log2_mono {a b : Nat} (h : a≤b) : a.log2≤b.log2 := by
  by_cases ha : a=0
  · subst a; rw [Nat.log2_zero]; exact Nat.zero_le _
  · have hb : b≠0 := by omega
    exact (Nat.le_log2 hb).2 (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem log2_double {a : Nat} (ha : 0<a) : (2*a).log2=a.log2+1 := by
  have hna : a≠0 := by omega
  have hnd : 2*a≠0 := by omega
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.log2_lt hnd).2
    rw [Nat.pow_succ]
    have h := Nat.lt_log2_self (n:=a)
    omega
  · apply (Nat.le_log2 hnd).2
    rw [Nat.pow_succ]
    have h := Nat.log2_self_le hna
    omega

variable [DecidableEq Q] [DecidableEq G]

open Machines in
theorem merger_grade (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (x y : Text Q G) (h : mergerRaw m s x y) :
    Nat.log2 (trailing s (parse x).data) = Nat.log2 (trailing s (parse y).data)+1 := by
  obtain ⟨he,hp,_⟩ := halves h
  rw [he]
  exact log2_double hp

theorem merger_forest (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    TreeLike (fun x y => mergerRaw m s x y ∨ mergerRaw m s y x) :=
  unit_tree (fun x => Nat.log2 (trailing s (parse x).data))
    (D:=mergerRaw m s) (fun _ _ _ => functionalRaw) (merger_grade m s)

theorem merger_path_bound (m : Tape.Machine Q G) (s : Tape.Config Q G)
    {p : Nat → Text Q G} {k : Nat}
    (e : Path (fun x y => mergerRaw m s x y ∨ mergerRaw m s y x) p k)
    (n : NoTurn p k) : k ≤ 2*Nat.log2 (p 0).length := by
  by_cases hk : k=0
  · omega
  let g := fun x : Text Q G => Nat.log2 (trailing s (parse x).data)
  obtain ⟨t,ht,hd,hu⟩ := unit_pieces g (D:=mergerRaw m s) (fun _ _ _ => functionalRaw) (merger_grade m s) e n
  have hgrade (x y : Text Q G) (h : mergerRaw m s x y) : g x ≤ Nat.log2 x.length := by
    obtain ⟨_,_,h⟩ := halves h
    exact log2_mono h
  have hg0 : g (p 0) ≤ Nat.log2 (p 0).length := by
    rcases e 0 (by omega) with h|h
    · exact hgrade _ _ h
    · have hsz := same_length h
      have hg := hgrade _ _ h
      have hh := merger_grade m s _ _ h
      change g (p 1) = g (p 0)+1 at hh
      change g (p 1) ≤ Nat.log2 (p (0+1)).length at hg
      rw [hsz] at hg
      omega
  have hlen : (p k).length = (p 0).length := by
    have h (i : Nat) (hi : i≤k) : (p i).length = (p 0).length := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rcases e i (by omega) with h|h
        · exact (same_length h).symm.trans (ih (by omega))
        · exact (same_length h).trans (ih (by omega))
    exact h k le_rfl
  have hgk : g (p k) ≤ Nat.log2 (p 0).length := by
    by_cases hk : k=0
    · simpa [hk] using hg0
    rcases e (k-1) (by omega) with h|h
    · have hg := hgrade _ _ h
      have hh := merger_grade m s _ _ h
      have hsz := same_length h
      have ht : k-1+1=k := by omega
      rw [ht] at hh hsz
      rw [hsz,hlen] at hg
      change g (p (k-1))=g (p k)+1 at hh
      omega
    · have hh : k-1+1=k := by omega
      rw [hh] at h
      simpa [hlen] using hgrade _ _ h
  have hd' := hd t (Nat.le_refl _)
  have hu' := hu k ht (Nat.le_refl _)
  omega

#print axioms merger_forest
#print axioms merger_path_bound
end RevTape
