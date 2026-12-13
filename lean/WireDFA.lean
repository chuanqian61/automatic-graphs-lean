import Enumeration

/- First-order wire format. No Lean function or decidability object is kept
   in a serialized automaton. The meaningful wire entry is the pair of
   numbers (source index, alphabet index); values outside a table go to 0. -/
namespace WireDFA
open Machines

structure Code where
  stateMax : Nat
  init : Nat
  moves : List (List Nat)
  final : List Bool
  deriving Repr

def bounded (s n : Nat) : Fin (s+1) :=
  if h : n < s+1 then ⟨n,h⟩ else 0

theorem bounded_id (s : Nat) (q : Fin (s+1)) : bounded s q.val = q := by
  simp [bounded,q.isLt]

def alphaIdx (a : Table A) (x : A) : Nat :=
  let _ : DecidableEq A := a.eq
  let _ : BEq A := instBEqOfDecidableEq
  a.values.idxOf x

theorem alphaRecover (a : Table A) (x : A) : a.values[alphaIdx a x]? = some x := by
  letI : DecidableEq A := a.eq
  letI : BEq A := instBEqOfDecidableEq
  letI : LawfulBEq A := inferInstance
  change a.values[a.values.idxOf x]? = some x
  have h := List.idxOf_lt_length (a:=x) (a.all x)
  rw [List.getElem?_eq_getElem h]
  congr
  exact eq_of_beq (List.findIdx_getElem (p := (· == x)) (xs := a.values) (w := h))

def serial (a : Table A) {n : Nat} (d : IndexedDFA A n) : Code :=
  ⟨n,d.init.val,List.ofFn (fun q : Fin (n+1) => a.values.map (fun x => (d.step q x).val)),
    List.ofFn d.out⟩

def examine (a : Table A) (c : Code) : IndexedDFA A c.stateMax :=
  ⟨bounded c.stateMax c.init,
    (fun q x => bounded c.stateMax ((c.moves.getD q.val []).getD (alphaIdx a x) 0)),
    (fun q => c.final.getD q.val false)⟩

theorem realFormat (a : Table A) {n : Nat} (d : IndexedDFA A n) :
    examine a (serial a d) = d := by
  cases d with
  | mk init step out =>
    change IndexedDFA.mk (bounded n init.val) _ _ = _
    congr 1
    · exact bounded_id .. 
    · funext q x
      let rows := List.ofFn (fun q : Fin (n+1) => a.values.map (fun y => (step q y).val))
      change bounded n (List.getD (List.getD rows q.val []) (alphaIdx a x) 0) = step q x
      have h : q.val < rows.length := by rw [show rows.length = n+1 by simp [rows]]; exact q.isLt
      rw [show List.getD rows q.val [] = a.values.map (fun y => (step q y).val) by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]; exact List.getElem_ofFn ..]
      rw [List.getD_eq_getElem?_getD,List.getElem?_map,alphaRecover]
      exact bounded_id .. 
    · funext q
      change (List.ofFn out).getD q.val false = out q
      have h : q.val < (List.ofFn out).length := by rw [List.length_ofFn]; exact q.isLt
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,List.getElem_ofFn]
      rfl

def encode (a : Table A) (d : DFA A) : Code := serial a (indexDFA d)
def decode (a : Table A) (c : Code) : DFA A := (examine a c).runDFA

theorem wire_roundtrip (a : Table A) (d : DFA A) (w : List A) :
    acc (decode a (encode a d)) w ↔ acc d w := by
  unfold decode encode
  rw [realFormat]
  exact indexDFA_correct d w

structure GraphCode where
  vertices : Code
  edges : Code
  deriving Repr

def graphEncode (v : DFA Bool) (e : DFA (PadPair Bool)) : GraphCode :=
  let a := Machines.boolTable
  let b := prod (optionTable a) (optionTable a)
  ⟨encode a v,encode b e⟩

def graphDecode (p : GraphCode) : DFA Bool × DFA (PadPair Bool) :=
  let a := Machines.boolTable
  let b := prod (optionTable a) (optionTable a)
  (decode a p.vertices,decode b p.edges)

theorem graphWire (v : DFA Bool) (e : DFA (PadPair Bool)) :
    (∀ x, acc (graphDecode (graphEncode v e)).1 x ↔ acc v x) ∧
      (∀ x, acc (graphDecode (graphEncode v e)).2 x ↔ acc e x) :=
  ⟨fun _ => wire_roundtrip ..,fun _ => wire_roundtrip ..⟩

end WireDFA
