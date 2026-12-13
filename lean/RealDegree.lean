import LinearDegree
import ReversibleTape

namespace LinearDegree
open History
variable {Q G C : Type}

/-- The original two-delimiter indexing, not the tick+3 variant. -/
def original (m : Tape.Machine Q G) (s : Tape.Config Q G) : Rules (RevTape.Cell Q G) :=
  ⟨RevTape.I s,RevTape.Z s,RevTape.J m,RevTape.forward m,RevTape.backward m,
    RevTape.uniqueI s,RevTape.uniqueZ s,RevTape.sizeI s,RevTape.sizeZ s,
    fun u v h => (RevTape.clock m u v h).2.symm⟩

def witnessWord (s : Tape.Config Q G) (N : Nat) : Word (RevTape.Cell Q G) :=
  ⟨0,[RevTape.first s 0],N-6⟩
def witnessChoice (s : Tape.Config Q G) (N i : Nat) : Word (RevTape.Cell Q G) :=
  ⟨6,[RevTape.last s i],N-(2*i+12)⟩

theorem smallArc (m : Tape.Machine Q G) (s : Tape.Config Q G) (hs : Tape.width s ≤ 4)
    (N i : Nat) (hi : i < peak N) :
    Arc (original m s) (witnessWord s N) (witnessChoice s N i) := by
  have hI : RevTape.I s (RevTape.first s 0) := ⟨0,hs,rfl⟩
  have hZ : RevTape.Z s (RevTape.last s i) := ⟨i,by omega,rfl⟩
  unfold peak at hi
  have hsize : N - 6 = (RevTape.last s i).size + (N-(2*i+12)) := by
    change N - 6 = 2*i+6+(N-(2*i+12)); omega
  unfold witnessWord
  rw [hsize]
  exact Arc.pack 0 (N-(2*i+12)) (RevTape.first s 0) (RevTape.last s i) [] [] hI hZ Joint.nil

theorem wordDegree (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (x : Word (RevTape.Cell Q G)) (ys : List (Word (RevTape.Cell Q G)))
    (h : ys.Nodup) (ok : ∀ y ∈ ys, adj (original m s) x y) :
    ys.length ≤ peak (spanW x) :=
  degree (original m s) x ys h id ok (fun _ _ _ _ he => he)

theorem maxAttained (m : Tape.Machine Q G) (s : Tape.Config Q G) (hs : Tape.width s ≤ 4)
    (N : Nat) (hN : 6 ≤ N) :
    ∃ x ys, spanW x = N ∧ List.Nodup ys ∧ ys.length = peak N ∧
      ∀ y ∈ ys, adj (original m s) x y := by
  refine ⟨witnessWord s N,(List.range (peak N)).map (witnessChoice s N),?_,?_,by simp,?_⟩
  · change 0+(6+0)+(N-6)=N;omega
  · apply OutputGrowth.map_unique _ List.nodup_range
    intro i hi j hj h
    have hh := congrArg Word.data h
    change [RevTape.last s i] = [RevTape.last s j] at hh
    have he := congrArg Row.size (List.cons.inj hh).1
    change 2*i+6=2*j+6 at he
    omega
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact Or.inl (smallArc m s hs N i (List.mem_range.mp hi))

theorem exactPeak (m : Tape.Machine Q G) (N : Nat) :
    (∀ x ys, spanW x=N → List.Nodup ys → (∀ y ∈ ys, adj (original m (Tape.start m)) x y) →
       ys.length ≤ peak N) ∧
    (6 ≤ N → ∃ x ys, spanW x=N ∧ List.Nodup ys ∧ ys.length=peak N ∧
       ∀ y ∈ ys, adj (original m (Tape.start m)) x y) := by
  constructor
  · intro x ys hx hy hw
    exact hx ▸ wordDegree m (Tape.start m) x ys hy hw
  · exact maxAttained m (Tape.start m) (by change 1 ≤ 4; decide) N

def color (w : Word C) : Nat :=
  let d := w.data.length+1
  ((w.pre + total d 0 w.data) / d) % 2

theorem jointLength (r : Rules C) {xs ys : List (Row C)}
    (j : Joint r xs ys) : xs.length=ys.length := by
  induction j <;> simp_all

theorem shiftedIdentity {m : Tape.Machine Q G} {s : Tape.Config Q G}
    {xs ys : List (RevTape.R Q G)} (j : Joint (original m s) xs ys) (z : RevTape.R Q G)
    (hz : RevTape.Z s z) (d i : Nat) (hd : d=i+ys.length+2) :
    total d i (ys++[z]) = total d (i+1) xs + d := by
  have hclock := RevTape.endTick _ _ hz
  induction j generalizing i with
  | nil =>
    simp [total,weight]
    simp at hd
    omega
  | @cons x y xs ys h _ ih =>
    obtain ⟨ht,hs⟩ := RevTape.clock m y x h
    have hw : weight d i y = weight d (i+1) x := by simp [weight,ht,hs]
    simp only [List.cons_append,total,hw,ih (i+1) (by simp at hd;omega)]
    omega

theorem ordinaryTwo {m : Tape.Machine Q G} {s : Tape.Config Q G}
    {x y : Word (RevTape.Cell Q G)} (arc : Arc (original m s) x y) : color x ≠ color y := by
  cases arc with
  | pack a b u z xs ys hu hz j =>
    have hl := jointLength _ j
    have ht := RevTape.startTick _ _ hu
    simp only [color,List.length_cons,List.length_append,List.length_nil,hl]
    have hw : weight (ys.length+1+1) 0 u = u.size := by simp [weight,ht]
    rw [total,hw,shiftedIdentity j z hz _ 0 (by omega)]
    rw [← Nat.add_assoc a u.size, ← Nat.add_assoc (a+u.size), Nat.add_div_right _ (by omega)]
    exact (show ∀ l : Nat, l%2 ≠ (l+1)%2 by intro l; omega) _

theorem properTwo {m : Tape.Machine Q G} {s : Tape.Config Q G}
    {x y : Word (RevTape.Cell Q G)} (h : adj (original m s) x y) :
    color x < 2 ∧ color y < 2 ∧ color x ≠ color y := by
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),h.elim ordinaryTwo
    (fun hx => Ne.symm (ordinaryTwo hx))⟩

#print axioms exactPeak
#print axioms properTwo
end LinearDegree
