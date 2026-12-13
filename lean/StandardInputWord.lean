import StandardTM0

namespace A07Standard
open Turing.PartrecToTM2

/-- Numerical tags for little-endian bits; tag 2 is the initial bottom/cons column. -/
def scan (s : Nat × List Nat) : Nat × List Nat :=
  if s.1 = 0 then s else (s.1 / 2, (s.1 % 2) :: s.2)

def numericInput (n : Nat) : List Nat :=
  2 :: ((scan^[n]) (n,[])).2

def decodeInputLetter (k : Nat) : TapeAlphabet :=
  if k = 2 then (true,Function.update (fun _ : K' => none) K'.main (some Γ'.cons))
  else (false,Function.update (fun _ : K' => none) K'.main
    (some (if k = 0 then Γ'.bit0 else Γ'.bit1)))

theorem numericInput_prim : Primrec numericInput := by
  have hscan : Primrec scan := by
    unfold scan
    have hn : Primrec (fun t : Nat × List Nat => t.1 / 2) :=
      Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
    have hm : Primrec (fun t : Nat × List Nat => t.1 % 2) :=
      Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)
    apply (Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const 0))
      Primrec.id (hn.pair (Primrec.list_cons.comp hm Primrec.snd))).of_eq
    intro t
    by_cases h : t.1 = 0
    · simp [h]
    · have hb : (t.1 == 0) = false := beq_eq_false_iff_ne.mpr h
      simp [h,hb]
  have hiter : Primrec (fun n : Nat => (scan^[n]) (n,([] : List Nat))) :=
    Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const []))
      (hscan.comp Primrec.snd).to₂
  exact Primrec.list_cons.comp (Primrec.const 2) (Primrec.snd.comp hiter)

theorem numericInput_computable : Computable numericInput := numericInput_prim.to_comp

theorem scan_small (x : Nat × List Nat) (h : ∀ a ∈ x.2, a < 2) :
    ∀ a ∈ (scan x).2, a < 2 := by
  unfold scan
  split
  · exact h
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Nat.mod_lt _ (by decide)
    · exact h _ ha

theorem numericInput_tags (n : Nat) :
    ∀ a ∈ numericInput n, a < 3 := by
  have h : ∀ k, ∀ a ∈ ((scan^[k]) (n,[])).2, a < 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact scan_small _ ih
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · decide
  · exact Nat.lt_trans (h n a ha) (by decide)

def bitsRev : PosNum → List Nat
  | .one => [1]
  | .bit0 p => bitsRev p ++ [0]
  | .bit1 p => bitsRev p ++ [1]

theorem scan_zero (xs : List Nat) : ∀ k, (scan^[k]) (0,xs) = (0,xs) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply',scan,ih]

private theorem scan_bit0 (p : PosNum) (xs : List Nat) :
    scan ((p.bit0 : Nat),xs) = ((p : Nat),0::xs) := by
  have hp := PosNum.to_nat_pos p
  have h0 : (p : Nat)+(p : Nat) ≠ 0 := by omega
  simp only [scan,Prod.fst,Prod.snd,h0,if_false,PosNum.cast_bit0,Prod.mk.injEq,List.cons.injEq]
  exact ⟨by omega,by omega,True.intro⟩

private theorem scan_bit1 (p : PosNum) (xs : List Nat) :
    scan ((p.bit1 : Nat),xs) = ((p : Nat),1::xs) := by
  have h0 : (p : Nat)+(p : Nat)+1 ≠ 0 := by omega
  simp only [scan,Prod.fst,Prod.snd,h0,if_false,PosNum.cast_bit1,Prod.mk.injEq,List.cons.injEq]
  exact ⟨by omega,by omega,True.intro⟩

theorem scan_pos (p : PosNum) (k : Nat) (xs : List Nat) (h : (p : Nat) ≤ k) :
    (scan^[k]) ((p : Nat),xs) = (0,bitsRev p ++ xs) := by
  induction p generalizing k xs with
  | one =>
    cases k with
    | zero => change 1 ≤ 0 at h; omega
    | succ k =>
      rw [Function.iterate_succ_apply]
      have h1 : (PosNum.one : Nat) = 1 := rfl
      rw [h1]
      have hscan : scan (1,xs) = (0,1::xs) := by simp [scan]
      rw [hscan,scan_zero]
      rfl
  | bit0 p ih =>
    have hp := PosNum.to_nat_pos p
    cases k with
    | zero => simp [PosNum.cast_bit0] at h; omega
    | succ k =>
      rw [Function.iterate_succ_apply,scan_bit0]
      rw [ih _ _ (by simp [PosNum.cast_bit0] at h; omega)]
      simp [bitsRev]
  | bit1 p ih =>
    cases k with
    | zero => simp [PosNum.cast_bit1] at h
    | succ k =>
      rw [Function.iterate_succ_apply,scan_bit1]
      rw [ih _ _ (by simp [PosNum.cast_bit1] at h; omega)]
      simp [bitsRev]

def topBit (b : Γ') : TapeAlphabet :=
  (false, Function.update (fun _ : K' => none) K'.main (some b))

theorem bitsRev_decode (p : PosNum) :
    (bitsRev p).map decodeInputLetter = (trPosNum p).reverse.map topBit := by
  induction p <;> simp_all only [bitsRev,trPosNum,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.map_append,List.map_cons,List.map_nil,decodeInputLetter,topBit,show ¬ 1=2 by decide,
    show ¬ 1=0 by decide,show ¬ 0=2 by decide,if_false,if_true]

private theorem inWord_bits (n : Nat) :
    inWord n = decodeInputLetter 2 :: (trNat n).reverse.map topBit := by
  simp [inWord,Turing.TM2to1.trInit,trList,List.reverse_append,topBit,decodeInputLetter]

theorem numericInput_decode (n : Nat) :
    (numericInput n).map decodeInputLetter = inWord n := by
  rw [inWord_bits]
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      simpa [Num.to_of_nat] using congrArg (fun z : Num => (z : Nat)) h
    subst n
    simp [numericInput]
  | pos p =>
    have hn : n = (p : Nat) := by
      simpa [Num.to_of_nat,Num.cast_pos] using congrArg (fun z : Num => (z : Nat)) h
    unfold numericInput
    rw [show (scan^[n]) (n,[]) = (0,bitsRev p) by
      rw [hn,scan_pos p (p : Nat) [] (Nat.le_refl _),List.append_nil]]
    simp [trNat,h,trNum,bitsRev_decode]

#print axioms numericInput_prim
#print axioms numericInput_tags
#print axioms numericInput_decode
end A07Standard
