import GapScan
import PredDFA
namespace Gap
open Machines
variable {A : Type}
def hd (a : Table A) : DFA (PadPair A) :=
  let _ := a.eq
  ⟨Option Bool,optionTable boolTable,none,
    fun s x => match s with
      | none => some (decide (x.1 ≠ x.2))
      | some b => some b, fun s => s.getD false⟩

theorem hd_zip (a : Table A) (l r : List A) : acc (hd a) (zipPad l r) ↔ l.head? ≠ r.head? := by
  let _ := a.eq
  have fixed (xs : List (PadPair A)) (b : Bool) :
      xs.foldl (hd a).step (some b) = some b := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  have aux (x : PadPair A) (xs : List (PadPair A)) :
      acc (hd a) (x::xs) ↔ x.1 ≠ x.2 := by
    change (hd a).out (xs.foldl (hd a).step (some (decide (x.1 ≠ x.2)))) = true ↔ _
    rw [fixed]; exact decide_eq_true_iff
  cases l <;> cases r
  · simp [acc,hd,zipPad]
  all_goals simp only [zipPad,aux,List.head?_cons,List.head?_nil]

def probe (a : Table A) (d : DFA (PadPair A)) (p : d.S) : DFA A :=
  VariablePred.predDFA a (universal A) (conj {d with init := p} (hd a)) (universal A)

theorem probe_ok (a : Table A) (d : DFA (PadPair A)) (p : d.S) (x : List A) :
    acc (probe a d p) x ↔ ∃ y, acc {d with init := p} (zipPad x y) ∧ x.head? ≠ y.head? := by
  have univ (z : List A) : acc (universal A) z := rfl
  simp only [probe,VariablePred.predDFA_ok,TapePatterns.logicalConv_eq,both,hd_zip,univ,true_and]

def diagonal (d : DFA (PadPair A)) (p : d.S) (x : A) := d.step p (some x,some x)
def combine (d : DFA (PadPair A)) (r : DFA A) (f : d.S → r.S) : Mark A :=
  ⟨⟨d.S × r.S,prod d.tab r.tab,(d.init,r.init),
    fun s x => (diagonal d s.1 x,r.step s.2 x),fun s => r.out s.2⟩,
   fun s => (s.1,f s.1)⟩

theorem combine_ok (d : DFA (PadPair A)) (r : DFA A) (f : d.S → r.S) (u x : List A) :
    let m := combine d r f
    m.valid (u.foldl m.d.step m.d.init) x = true ↔
      r.out (x.foldl r.step (f (u.foldl (diagonal d) d.init))) = true := by
  let m := combine d r f
  have ff (w : List A) (s : d.S × r.S) :
      w.foldl m.d.step s = (w.foldl (diagonal d) s.1,w.foldl r.step s.2) := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => exact ih (m.d.step s a)
  change m.d.out (x.foldl m.d.step (m.mark (u.foldl m.d.step m.d.init))) = true ↔ _
  rw [ff,ff]; rfl

def graphMark (a : Table A) (d : DFA (PadPair A)) : Mark A :=
  combine d (probe a d d.init) (fun p => (probe a d p).init)

theorem graphMark_ok (a : Table A) (d : DFA (PadPair A)) (u x : List A) :
    let m := graphMark a d
    m.valid (u.foldl m.d.step m.d.init) x = true ↔
    ∃ y, acc d (zipPad (u++x) (u++y)) ∧ x.head? ≠ y.head? := by
  have pre (y : List A) (p : d.S) :
      (zipPad (u++x) (u++y)).foldl d.step p =
      (zipPad x y).foldl d.step (u.foldl (diagonal d) p) := by
    induction u generalizing p with
    | nil => rfl
    | cons a u ih => simp only [List.cons_append,zipPad,List.foldl_cons]; exact ih (diagonal d p a)
  refine (combine_ok d (probe a d d.init) (fun p => (probe a d p).init) u x).trans ?_
  change acc (probe a d (u.foldl (diagonal d) d.init)) x ↔ _
  rw [probe_ok]; simp only [acc,pre]

end Gap
