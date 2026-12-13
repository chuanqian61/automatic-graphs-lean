import SerializedReductions

/- A natural-number wire index for the complete output. The inverse
   rejects truncation and trailing symbols; no effects or classical
   choice occur in the codec itself. -/
namespace NatCodec

structure Codec (A : Type) where
  put : A → List Bool
  get : List Bool → Option (A × List Bool)
  read_write : ∀ a tail, get (put a ++ tail) = some (a,tail)

def unary (n : Nat) : List Bool := List.replicate n true ++ [false]

def count (n : Nat) : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: tail => some (n,tail)
  | true :: tail => count (n+1) tail

theorem count_unary (n k : Nat) (tail : List Bool) :
    count n (unary k ++ tail) = some (n+k,tail) := by
  induction k generalizing n with
  | zero => simp [unary,count]
  | succ k ih =>
    change count (n+1) (unary k ++ tail) = some (n+(k+1),tail)
    rw [ih]
    congr 2
    omega

def nat : Codec Nat := ⟨unary,count 0,by intro n l; simpa using count_unary 0 n l⟩

def bool : Codec Bool where
  put b := [b]
  get l := match l with
    | [] => none
    | b :: l => some (b,l)
  read_write _ _ := rfl

def prod (a : Codec A) (b : Codec B) : Codec (A × B) where
  put x := a.put x.1 ++ b.put x.2
  get l := do
    let (x,ll) ← a.get l
    let (y,lt) ← b.get ll
    return ((x,y),lt)
  read_write x l := by simp [List.append_assoc,a.read_write,b.read_write]

def listBody (a : Codec A) : Nat → List Bool → Option (List A × List Bool)
  | 0, l => some ([],l)
  | n+1, l => do
    let (x,l') ← a.get l
    let (xs,t) ← listBody a n l'
    return (x::xs,t)

theorem listBody_write (a : Codec A) (xs : List A) (tail : List Bool) :
    listBody a xs.length (xs.flatMap a.put ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [listBody,List.flatMap_cons,List.append_assoc,a.read_write,ih]

def list (a : Codec A) : Codec (List A) where
  put xs := nat.put xs.length ++ xs.flatMap a.put
  get l := do
    let (n,t) ← nat.get l
    listBody a n t
  read_write xs tail := by
    simp [List.append_assoc,nat.read_write,listBody_write]

def reprEquiv (a : Codec A) (out : B → A) (inn : A → B)
    (h : ∀ x, inn (out x) = x) : Codec B where
  put b := a.put (out b)
  get l := (a.get l).map (fun x => (inn x.1,x.2))
  read_write x tail := by simp [a.read_write,h]

open Machines in
def image : Codec DFAImage :=
  reprEquiv (prod nat (prod nat (prod (list (list nat)) (list bool))))
    (fun d => (d.statesMinusOne,d.initial,d.transition,d.final))
    (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩) (by intro d; cases d; rfl)

def graph : Codec SerializedReductions.GraphImage :=
  reprEquiv (prod image image) (fun g => (g.vertices,g.edges)) (fun t => ⟨t.1,t.2⟩)
    (by intro g; cases g; rfl)

def bitVal (b : Bool) := if b then 1 else 0

def pack : List Bool → Nat
  | [] => 1
  | x :: xs => 2 * pack xs + bitVal x

def unpack (n : Nat) : Option (List Bool) :=
  if n ≤ 1 then if n = 1 then some [] else none
  else (unpack (n/2)).map (fun xs => (n%2=1 |> decide) :: xs)
termination_by n
decreasing_by omega

theorem pack_pos (l : List Bool) : 0 < pack l := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    simp only [pack]
    omega

theorem unpack_pack (l : List Bool) : unpack (pack l) = some l := by
  induction l with
  | nil => simp [pack,unpack]
  | cons b xs ih =>
    have hp := pack_pos xs
    have hn : ¬ (2 * pack xs + bitVal b ≤ 1) := by omega
    have hd : (2 * pack xs + bitVal b) / 2 = pack xs := by
      cases b <;> simp [bitVal] <;> omega
    have hr : (2 * pack xs + bitVal b) % 2 = bitVal b := by
      cases b <;> simp [bitVal] <;> omega
    rw [pack,unpack,if_neg hn,hd,ih,hr]
    cases b <;> rfl

def number (a : Codec A) (x : A) : Nat := pack (a.put x)

def interpret (a : Codec A) (n : Nat) : Option A := do
  let w ← unpack n
  let (x,l) ← a.get w
  if l.isEmpty then some x else none

theorem number_correct (a : Codec A) (x : A) : interpret a (number a x) = some x := by
  unfold interpret number
  rw [unpack_pack]
  change (a.get (a.put x)).bind _ = _
  have h := a.read_write x []
  simpa using congrArg (fun x : Option (A × List Bool) => x.bind
    (fun (q,l) => if l.isEmpty then some q else none)) h

def graphNumber := number graph
def interpretGraph := interpret graph

theorem graph_index_correct (g : SerializedReductions.GraphImage) :
    interpretGraph (graphNumber g) = some g := number_correct graph g

end NatCodec

namespace NatCodec
open Machines SerializedReductions

def bclNumber (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : Nat :=
  graphNumber (cliqueOut q g m)

def rcNumber (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : Nat :=
  graphNumber (colorOut q g m)

def rsNumber (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : Nat :=
  number (prod image image) (diagonalImage, relationOut q g m)

def natBCL (n : Nat) : Prop :=
  ∃ p, interpretGraph n = some p ∧ boundedCliques (vertex p) (edge p)

def natFC (n : Nat) : Prop :=
  ∃ p, interpretGraph n = some p ∧ finiteColor (vertex p) (edge p)

def natRC (n : Nat) : Prop :=
  ∃ p, interpretGraph n = some p ∧ regularColor (vertex p) (edge p)

def natRS (n : Nat) : Prop :=
  ∃ p q, interpret (prod image image) n = some (p,q) ∧
    ∃ rs : List (DFA Bool × DFA Bool),
      recognizedSep (deserializeDFA binaryPairs p) (deserializeDFA binaryPairs q) rs

theorem nat_bcl_native (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    natBCL (bclNumber q g m) ↔ RawReduction.halts m := by
  simp [natBCL,bclNumber,graph_index_correct,clique_out]

theorem nat_fc_native (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    natFC (bclNumber q g m) ↔ RawReduction.halts m := by
  simp [natFC,bclNumber,graph_index_correct,ordinary_out]

theorem nat_rc_native (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    natRC (rcNumber q g m) ↔ RawReduction.halts m := by
  simp [natRC,rcNumber,graph_index_correct,regular_out]

theorem nat_rs_native (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    natRS (rsNumber q g m) ↔ RawReduction.halts m := by
  unfold natRS rsNumber
  rw [number_correct,← diagonal_out q g m]
  constructor
  · rintro ⟨a,b,h,ha⟩
    cases h
    exact ha
  · intro h
    exact ⟨diagonalImage,relationOut q g m,rfl,h⟩

end NatCodec
