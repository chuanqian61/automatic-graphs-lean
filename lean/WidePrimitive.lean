import WideGeometry
import WideEnd
import PrimTables

/-! Uniform ordinary two-coloring for all source keys, without an oracle for runs:
scan rows with a finite DFA and a reset/increment counter. Both the scanner
and the log-parity rule are primitive recursive. -/
namespace FixedSource
open Machines RawDegree A07Standard PrimDFA
variable {Q : Type}
namespace Shadow

def stop : Sym Q → Bool
  | .stop => true
  | _ => false

def idle : Sym Q → Bool
  | .blank => true
  | _ => false

variable (d : DFA (Sym Q))

def update (p : ℕ × d.S) (t : Sym Q) : ℕ × d.S :=
  (bif stop t then (bif d.out (d.step p.2 t) then p.1+1 else 0) else p.1,
   bif stop t || idle t then d.init else d.step p.2 t)

theorem dataStep (n : ℕ) (q : d.S) (l : List (RawDegree.Column (FoldedTape.State Q) (FoldedTape.Cell TapeAlphabet))) :
    (l.map Symbol.data).foldl (update d) (n,q) =
      (n,(l.map Symbol.data).foldl d.step q) := by
  induction l generalizing q with
  | nil => rfl
  | cons t l ih => exact ih _

theorem rowStep (n : ℕ) (r : Row Q) :
    (row r).foldl (update d) (n,d.init) =
      (bif d.out ((row r).foldl d.step d.init) then n+1 else 0,d.init) := by
  simp only [RawDegree.row,List.foldl_cons,List.foldl_append,List.foldl_nil]
  change update d (((cols r).map Symbol.data).foldl (update d)
    (n,d.step d.init (.head r.payload.1))) .stop = _
  rw [dataStep];rfl

theorem blank (i n : ℕ) :
    (List.replicate i Symbol.blank).foldl (update d) (n,d.init) = (n,d.init) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ];exact ih

theorem primCount [Primcodable (Sym Q)] (a : Table (Sym Q)) :
    Primrec (fun l : List (Sym Q) => (l.foldl (update d) (0,d.init)).1) := by
  letI := primTable d.tab
  letI := finiteTable a
  letI := finiteTable d.tab
  letI := finiteTable (Machines.prod d.tab a)
  have ht : Primrec (fun p : (ℕ × d.S) × Sym Q => (p.1.2,p.2)) :=
    (Primrec.snd.comp Primrec.fst).pair Primrec.snd
  have hn : Primrec (fun p : (ℕ × d.S) × Sym Q => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hs : Primrec (fun p : (ℕ × d.S) × Sym Q => update d p.1 p.2) :=
    (Primrec.cond ((Primrec.dom_fintype stop).comp Primrec.snd)
      (Primrec.cond ((Primrec.dom_fintype (fun p : d.S × Sym Q => d.out (d.step p.1 p.2))).comp ht)
        (Primrec.succ.comp hn) (Primrec.const 0)) hn).pair
      ((Primrec.dom_fintype (fun p : d.S × Sym Q =>
          bif stop p.2 || idle p.2 then d.init else d.step p.1 p.2)).comp ht)
  exact Primrec.fst.comp (Primrec.list_foldl Primrec.id (Primrec.const (0,d.init))
    (hs.comp Primrec.snd).to₂)

variable (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))

theorem rows (l : List (Row Q)) (h : ∀ r ∈ l, weak r) :
    (l.flatMap row).foldl (update (endTest S a)) (0,(endTest S a).init) =
      (terminalCount S a l,(endTest S a).init) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l r ih =>
    have hw := h r (by simp)
    have hm : (endTest S a).out ((row r).foldl (endTest S a).step (endTest S a).init)
        = marker S a r :=
      Bool.eq_iff_iff.mpr ((endTest_weak S a r hw).trans (mark_ok S a r hw).symm)
    rw [List.flatMap_append,List.flatMap_singleton,List.foldl_append,
      ih (fun r hr => h _ (List.mem_append_left _ hr)),rowStep,hm]
    cases he : marker S a r <;> simp [terminalCount,he]

def total (x : List (Sym Q)) := (x.foldl (update (endTest S a)) (0,(endTest S a).init)).1

theorem agree (u : LayoutQ Q) (h : admissible u) :
    total S a (RawDegree.encode u) = countWord S a (RawDegree.encode u) := by
  rw [countWord,weak_parse _ h]
  simp only [total,RawDegree.encode,Machines.padWord,List.foldl_append,blank,rows S a _ h.2]

def paint (x : List (Sym Q)) : Fin 2 := ⟨(total S a x).log2 % 2,Nat.mod_lt _ (by decide)⟩

theorem proper (x y : List (Sym Q)) (h : allAdj S x y) : paint S a x ≠ paint S a y := by
  have hne := allColor S a x y h
  unfold paint
  rcases h with ⟨_,u,v,h,rfl,rfl⟩|⟨_,u,v,h,rfl,rfl⟩ <;>
    simp only [agree _ _ _ h.ok.1,agree _ _ _ h.ok.2.1] <;> exact hne

private theorem twoPow : Primrec (fun n : Nat => 2^n) := by
  have h : Primrec (fun t : ℕ × ℕ × ℕ => t.2.2*2) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const _)
  apply (Primrec.nat_rec' Primrec.id (Primrec.const 1) h.to₂).of_eq
  intro n
  suffices hv : ∀ k : ℕ, Nat.rec (motive:=fun _ => ℕ) 1 (fun _ t => t*2) k=2^k from hv n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,←ih]

theorem primLog : Primrec Nat.log2 := by
  have h : Primrec (fun t : ℕ × ℕ × ℕ => if 2^(t.2.1+1) ≤ t.1 then t.2.1+1 else t.2.2) :=
    Primrec.ite (Primrec.nat_le.comp
      (twoPow.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  apply (Primrec.nat_rec' Primrec.id (Primrec.const 0) h.to₂).of_eq
  intro n
  by_cases hn : n=0
  · subst n;rw [Nat.log2_zero];rfl
  have hv : ∀ k : ℕ, Nat.rec (motive:=fun _ => ℕ) 0
      (fun j t => if 2^(j+1)≤n then j+1 else t) k = min k n.log2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      change (if 2^(k+1)≤n then k+1 else Nat.rec (motive:=fun _ => ℕ) 0 (fun j t => if 2^(j+1)≤n then j+1 else t) k)=_
      rw [ih]; simp only [←Nat.le_log2 hn]
      split <;> omega
  exact (hv n).trans (Nat.min_eq_right (Nat.log2_le_self _))

theorem primPaint [Primcodable (Sym Q)] : Primrec (paint S a) := by
  have hc : Primrec (total S a) := primCount (endTest S a) a
  have hp : Primrec (fun w => (total S a w).log2 % 2) :=
    Primrec.nat_mod.comp (primLog.comp hc) (Primrec.const _)
  apply (Primrec.ite (Primrec.eq.comp hp (Primrec.const 0))
    (Primrec.const (0 : Fin 2)) (Primrec.const 1)).of_eq
  intro x
  apply Fin.ext
  simp only [paint]
  split <;> simp only [Fin.val_zero,Fin.val_one] <;> omega

end Shadow

theorem primLift (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))
    {A : Type} (aa : Table A) (s : A → Sym Q) :
    letI := PrimDFA.primTable aa
    ∃ c : List A → Fin 2, Primrec c ∧ ∀ u v, allAdj S (u.map s) (v.map s) → c u ≠ c v := by
  letI := PrimDFA.primTable aa
  letI := PrimDFA.finiteTable aa
  letI := PrimDFA.primTable a
  have hm : Primrec (fun w : List A => w.map s) :=
    Primrec.list_map Primrec.id ((Primrec.dom_fintype s).comp Primrec.snd).to₂
  exact ⟨_,(Shadow.primPaint S a).comp hm,fun u v => Shadow.proper S a _ _⟩

#print axioms Shadow.primPaint
#print axioms Shadow.proper
#print axioms primLift
end FixedSource
