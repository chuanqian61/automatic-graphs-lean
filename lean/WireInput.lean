import StandardInputWord
import StandardGraphWitness
import DirectInput
import SeededReductions
import ClassificationAssembly

namespace WireInput
open A07Standard Machines FoldedTape
variable {Q : Type}

def fixedState (q : Table Q) : Table (State Q) :=
  TapePatterns.alphabetSum ⟨[()],by intro x; cases x; simp,inferInstance⟩
    (Machines.prod q boolTable)

abbrev Sym (Q : Type) := TapePatterns.Symbol (State Q) (Cell TapeAlphabet)

def inputCodes (a : Table (Sym Q)) (m : Source Q TapeAlphabet) (n : Nat) : List Nat :=
  (Tape.encode (directInput m (inWord n))).map (alphabetIndex a)

def tag (a : Table (Sym Q)) (m : Source Q TapeAlphabet) (b : Nat) : Nat :=
  alphabetIndex a (.inl ⟨decodeInputLetter b,m.blank,false⟩)

theorem tag_prim (a : Table (Sym Q)) (m : Source Q TapeAlphabet) : Primrec (tag a m) := by
  refine (Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const 2))
    (Primrec.const (tag a m 2)) (Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const 0))
      (Primrec.const (tag a m 0)) (Primrec.const (tag a m 1)))).of_eq ?_
  intro x
  by_cases h2 : x=2
  · subst x; rfl
  by_cases h0 : x=0
  · subst x; rfl
  have p := beq_eq_false_iff_ne.mpr h2
  have q := beq_eq_false_iff_ne.mpr h0
  simp [p,q,tag,decodeInputLetter,h2,h0]

theorem inputCodes_prim (a : Table (Sym Q)) (m : Source Q TapeAlphabet) :
    Primrec (inputCodes a m) := by
  let k := alphabetIndex a (.inr (.inr (m.start,false), ⟨decodeInputLetter 2,m.blank,true⟩))
  have hp : Primrec (fun n => (numericInput n).tail) := Primrec.list_tail.comp numericInput_prim
  refine (Primrec.list_cons.comp (Primrec.const k)
    (Primrec.list_map hp ((tag_prim a m).comp Primrec.snd).to₂)).of_eq ?_
  intro n
  unfold inputCodes
  rw [← numericInput_decode]
  simp [Tape.encode,directInput,numericInput,k,List.map_map,Function.comp_def,tag]

#print axioms inputCodes_prim
end WireInput
