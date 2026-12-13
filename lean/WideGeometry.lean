import WideFunction
import MergerGeometry

namespace FixedSource
open A07Standard RevTape RawDegree LinearDegree
open ForestWalk (Path NoTurn TreeLike)
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet) (a : Machines.Table (Sym Q))
def allAdj (x y : List (Sym Q)) := allRaw S x y ∨ allRaw S y x
def grade (x : List (Sym Q)) := (countWord S a x).log2
def shade (x : List (Sym Q)) : Fin 2 := ⟨grade S a x % 2,Nat.mod_lt _ (by decide)⟩

private theorem log2_mono {a b : Nat} (h : a≤b) : a.log2≤b.log2 := by
  by_cases ha : a=0
  · subst a; rw [Nat.log2_zero]; exact Nat.zero_le _
  · have hb : b≠0 := by omega
    exact (Nat.le_log2 hb).2 (Nat.le_trans (Nat.log2_self_le ha) h)

theorem allGrade (x y : List (Sym Q)) (h : allRaw S x y) : grade S a x=grade S a y+1 := by
  obtain ⟨he,hp,_⟩ := allHalves S a h
  unfold grade
  rw [he]
  have double {m : Nat} (ha : 0<m) : (2*m).log2=m.log2+1 := by
    have hna : m≠0 := by omega
    have hnd : 2*m≠0 := by omega
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.log2_lt hnd).2
      rw [Nat.pow_succ]
      have h := Nat.lt_log2_self (n:=m)
      omega
    · apply (Nat.le_log2 hnd).2
      rw [Nat.pow_succ]
      have h := Nat.log2_self_le hna
      omega
  exact double hp

theorem allColor (x y : List (Sym Q)) (h : allAdj S x y) : shade S a x ≠ shade S a y := by
  intro he
  have hh := congrArg Fin.val he
  simp only [shade] at hh
  rcases h with h|h <;> have := allGrade S a _ _ h <;> omega

include a in
theorem allTree : TreeLike (allAdj S) :=
  unit_tree (grade S a) (D:=allRaw S) allFunctional (allGrade S a)

theorem gradeBound (x : List (Sym Q)) : grade S a x ≤ Nat.log2 x.length := by
  apply log2_mono
  have hlen (n : Nat) (w : List (Sym Q)) : (readBody n w).1.length ≤ n := by
    induction n generalizing w with
    | zero => simp [readBody]
    | succ n ih =>
      cases h : readRow w with
      | none => simp [readBody,h]
      | some p => simpa [readBody,h] using ih p.2
  have hle : ∀ w : List (Row Q), (w.takeWhile (marker S a)).length ≤ w.length := by
    intro w
    induction w with
    | nil => rfl
    | cons y ys ih => cases hh : marker S a y <;> simp [hh,ih]
  exact Nat.le_trans (hle _) (Nat.le_trans (Nat.le_of_eq List.length_reverse) (hlen _ _))

include a in
theorem allPath {p : ℕ → List (Sym Q)} {k : Nat} (e : Path (allAdj S) p k) (n : NoTurn p k) :
    k ≤ 2*Nat.log2 (p 0).length := by
  have hlen : (p k).length = (p 0).length := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hi : (p k).length = (p 0).length := by
        apply ih (fun i hi => e i (by omega)) (fun i hi => n i (by omega))
      rcases e k (by omega) with h|h
      · exact (allLength h).symm.trans hi
      · exact (allLength h).trans hi
  obtain ⟨t,ht,hd,hu⟩ := unit_pieces (grade S a) (D:=allRaw S) allFunctional (allGrade S a) e n
  have hg0 := gradeBound S a (p 0)
  have hgk := gradeBound S a (p k)
  rw [hlen] at hgk
  have hd' := hd t (Nat.le_refl _)
  have hu' := hu k ht (Nat.le_refl _)
  omega

include a in
theorem allDiameter (n : ℕ) : PortsRC.diameterAtMost (allAdj S) n (2*n.log2) := by
  intro p k hp h
  obtain ⟨q,m,hq,h0,h1,nt⟩ := PortsRC.simplify_path hp
  refine ⟨q,m,hq,h0,h1,?_⟩
  rw [←h,h0]
  exact allPath S a hq nt

#print axioms allTree
#print axioms allDiameter
#print axioms allColor
end FixedSource
