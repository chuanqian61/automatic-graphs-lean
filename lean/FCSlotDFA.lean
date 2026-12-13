import FCSegments

namespace FCSlotDFA
open Machines RawScanners TapePatterns FCRawSwitch
variable {A : Type}

abbrev Cell (A : Type) := Letter A × Bool
abbrev Slot (A : Type) := List (Cell A)
abbrev Duo (A : Type) := List (Cell A × Cell A)
def base (x : Slot A) := x.map Prod.fst
def tags (x : Slot A) := x.map Prod.snd
def left (x : Duo A) := x.map Prod.fst
def right (x : Duo A) := x.map Prod.snd
def one : DFA Bool :=
  ⟨Option Bool, Machines.optionTable Machines.boolTable,some false,
    fun s b => if b then (if s = some false then some true else none) else s,
    fun s => s == some true⟩

theorem one_ok (w : List Bool) : acc one w ↔ w.count true = 1 := by
  have ha (s : Option Bool) :
      one.out (w.foldl one.step s) = true ↔
      (s = some false ∧ w.count true = 1 ∨ s = some true ∧ w.count true = 0) := by
    induction w generalizing s with
    | nil => simp [one]
    | cons b w ih =>
      rw [List.foldl_cons,ih]
      cases s with
      | none => cases b <;> simp [one,List.count_cons]
      | some a => cases a <;> cases b <;> simp [one,List.count_cons]
  exact (ha (some false)).trans (by simp)

def neg (d : DFA A) := {d with out := fun s => !(d.out s)}
theorem neg_ok (d : DFA A) (w : List A) : acc (neg d) w ↔ ¬ acc d w := by
  simp [neg,acc]

variable (D : Source A) (eligible : A → Bool)
def Good (x : Slot A) :=
  (Valid D false (base x) ∨ Valid D true (base x)) ∧
    (tags x).count true = 1 ∧ ∀ p ∈ x, p.2 = true → eligible p.1.2 = true

def Pass (w : Duo A) :=
  Good D eligible (left w) ∧ Good D eligible (right w) ∧
  tags (left w) ≠ tags (right w) ∧
  (base (left w) = base (right w) ∨ Edge D (base (left w)) (base (right w)))

def slotDFA : DFA (Cell A) :=
  conj (preMap (vertexDFA D) Prod.fst) (conj (preMap one Prod.snd)
    (allBy fun p => !p.2 || eligible p.1.2))

theorem slot_ok (x : Slot A) : acc (slotDFA D eligible) x ↔ Good D eligible x := by
  simp only [slotDFA,both,preMap_ok,vertexDFA,RawAssembly.either_ok,guard_ok,one_ok,
    allBy_correct,Good,base,tags]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro p
  cases h : p.2 <;> simp

def changed := neg (preMap (FCRawSwitch.eqDFA (alphabet D)) (fun p : Cell A × Cell A => (p.1.1,p.2.1)))
def different := neg (preMap (FCRawSwitch.eqDFA Machines.boolTable)
    (fun p : Cell A × Cell A => (p.1.2,p.2.2)))
def joined := preMap (edgeDFA D) (fun p : Cell A × Cell A => (some p.1.1,some p.2.1))

theorem track (w : List (A × A)) {B : Type} (f : A → B) :
    w.map (fun p => (f p.1,f p.2)) = ((w.map Prod.fst).map f).zip ((w.map Prod.snd).map f) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem changed_ok (w : Duo A) :
    acc (changed D) w ↔ base (left w) ≠ base (right w) := by
  rw [changed,neg_ok,preMap_ok,track w Prod.fst,FCRawSwitch.eq_ok _ _ _ (by simp)]
  rfl

theorem different_ok (w : Duo A) :
    acc different w ↔ tags (left w) ≠ tags (right w) := by
  rw [different,neg_ok,preMap_ok,track w Prod.snd,FCRawSwitch.eq_ok _ _ _ (by simp)]
  rfl

theorem pairPad (w : Duo A) :
    w.map (fun p => (some p.1.1,some p.2.1)) = zipPad (base (left w)) (base (right w)) := by
  induction w with
  | nil => simp [left,right,base,zipPad]
  | cons a w ih =>
    simp only [base,left,right,List.map_cons,zipPad] at *
    exact congrArg (List.cons _) ih

theorem joined_ok (w : Duo A) :
    acc (joined D) w ↔ Edge D (base (left w)) (base (right w)) := by
  rw [joined,preMap_ok,pairPad]
  simpa only [compiled,serialize_recognizes] using edgeExact D (base (left w)) (base (right w))

def passDFA : DFA (Cell A × Cell A) :=
  conj (BC73Raw.leftDFA (slotDFA D eligible)) (conj (BC73Raw.rightDFA (slotDFA D eligible))
    (conj different (RawAssembly.either (neg (changed D)) (joined D))))

theorem pair_ok (w : Duo A) : acc (passDFA D eligible) w ↔ Pass D eligible w := by
  simp only [passDFA,both,BC73Raw.left_ok,BC73Raw.right_ok,slot_ok,different_ok,RawAssembly.either_ok,
    neg_ok,changed_ok,Classical.not_not,joined_ok,Pass,left,right]

#print axioms slot_ok
#print axioms pair_ok
end FCSlotDFA
