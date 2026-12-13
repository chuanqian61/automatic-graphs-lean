import Enumeration

namespace Machines

/-- Bare finite DFA description: no function, proof or dependent field is stored. -/
structure DFAImage where
  statesMinusOne : Nat
  initial : Nat
  transition : List (List Nat)
  final : List Bool
  deriving Repr

def alphabetIndex (a : Table A) (x : A) : Nat := by
  letI := a.eq
  letI : BEq A := instBEqOfDecidableEq
  exact a.values.idxOf x

private theorem alphabet_recover (a : Table A) (x : A) :
    a.values[alphabetIndex a x]? = some x := by
  letI := a.eq
  letI : BEq A := instBEqOfDecidableEq
  letI : LawfulBEq A := inferInstance
  have h := List.idxOf_lt_length (a:=x) (a.all x)
  unfold alphabetIndex
  rw [List.getElem?_eq_getElem h]
  congr
  apply eq_of_beq
  exact List.findIdx_getElem (p := (· == x)) (xs := a.values) (w := h)

def exportIndexed (a : Table A) {n : Nat} (d : IndexedDFA A n) : DFAImage :=
  ⟨n,d.init.val,(List.ofFn fun q => a.values.map (fun x => (d.step q x).val)),
    List.ofFn fun q => d.out q⟩

def importImage (a : Table A) (d : DFAImage) : IndexedDFA A d.statesMinusOne :=
  let ok := fun i => (⟨i % (d.statesMinusOne + 1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin (d.statesMinusOne+1))
  ⟨ok d.initial,
    fun q x => ok ((d.transition[q.val]?.getD [])[alphabetIndex a x]?.getD 0),
    fun q => d.final[q.val]?.getD false⟩

theorem importExport (a : Table A) {n : Nat} (d : IndexedDFA A n) :
    importImage a (exportIndexed a d) = d := by
  cases d with
  | mk q f out =>
    change IndexedDFA.mk _ _ _ = IndexedDFA.mk q f out
    congr
    · apply Fin.ext
      exact Nat.mod_eq_of_lt q.isLt
    · funext j x
      apply Fin.ext
      change ((List.ofFn (fun i : Fin (n+1) => a.values.map (fun x => (f i x).val)))[j.val]?.getD [])[alphabetIndex a x]?.getD 0 % (n+1) = (f j x).val
      rw [List.getElem?_ofFn]
      have hj : j.val < n+1 := j.isLt
      simp only [hj,dif_pos,if_pos,dite_true,Option.getD_some,List.getElem?_map,alphabet_recover,Option.map_some]
      exact Nat.mod_eq_of_lt (f j x).isLt
    · funext j
      change (List.ofFn out)[j.val]?.getD false = out j
      rw [List.getElem?_ofFn]
      have hj : j.val < n+1 := j.isLt
      simp [hj]

def serializeDFA (a : Table A) (d : DFA A) : DFAImage := exportIndexed a (indexDFA d)
def deserializeDFA (a : Table A) (d : DFAImage) : DFA A := (importImage a d).runDFA

theorem serialize_recognizes (a : Table A) (d : DFA A) (w : List A) :
    acc (deserializeDFA a (serializeDFA a d)) w ↔ acc d w := by
  unfold deserializeDFA serializeDFA
  rw [importExport]
  exact indexDFA_correct d w

#print axioms importExport
#print axioms serialize_recognizes

end Machines
