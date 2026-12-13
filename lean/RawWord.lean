import Frames
import Automata

/- The raw alphabet is disjoint by construction. Payload is always followed by
   all padding, and the next header (or end of word) delimits each slot. -/
namespace BC73Raw

inductive Head where
  | outside | begin | cont
  deriving DecidableEq, Repr

inductive Letter (A : Type) where
  | mark (h : Head)
  | data (a : A)
  | pad
  deriving DecidableEq, Repr

structure Slot (A : Type) where
  head : Head
  data : List A
  padding : Nat
  deriving DecidableEq, Repr

def codeSlot (s : Slot A) : List (Letter A) :=
  .mark s.head :: s.data.map Letter.data ++ List.replicate s.padding Letter.pad

def code (ss : List (Slot A)) : List (Letter A) := ss.flatMap codeSlot

/- All slots, including those marked outside, retain their original payload. -/
def scan : Head → List A → Nat → List (Letter A) → Option (List (Slot A))
  | h, rev, n, [] => some [⟨h, rev.reverse, n⟩]
  | h, rev, n, .mark h' :: xs =>
      (scan h' [] 0 xs).map (⟨h, rev.reverse, n⟩ :: ·)
  | h, rev, 0, .data a :: xs => scan h (a :: rev) 0 xs
  | _, _, _+1, .data _ :: _ => none
  | h, rev, n, .pad :: xs => scan h rev (n+1) xs

def parse : List (Letter A) → Option (List (Slot A))
  | [] => some []
  | .mark h :: xs => scan h [] 0 xs
  | _ => none

theorem scan_data (h : Head) (xs rev : List A) (tail : List (Letter A)) :
    scan h rev 0 (xs.map Letter.data ++ tail) = scan h (xs.reverse ++ rev) 0 tail := by
  induction xs generalizing rev with
  | nil => simp
  | cons a xs ih => simp [scan, ih, List.append_assoc]

theorem scan_pad (h : Head) (rev : List A) (n k : Nat) (tail : List (Letter A)) :
    scan h rev n (List.replicate k Letter.pad ++ tail) = scan h rev (n+k) tail := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, scan, ih]
    rw [show n+1+k=n+(k+1) by omega]

theorem scan_tail (h : Head) (rev : List A) (n : Nat) (ss : List (Slot A)) :
    scan h rev n (code ss) = (parse (code ss)).map (⟨h, rev.reverse, n⟩ :: ·) := by
  cases ss <;> simp [code, codeSlot, parse, scan]

theorem parse_code (ss : List (Slot A)) : parse (code ss) = some ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change scan s.head [] 0
      ((s.data.map Letter.data ++ List.replicate s.padding Letter.pad) ++ code ss) = _
    rw [List.append_assoc, scan_data]
    simp only [List.append_nil]
    rw [scan_pad, Nat.zero_add, scan_tail, ih]
    simp

theorem code_inj {ss ts : List (Slot A)} (h : code ss = code ts) : ss = ts :=
   Option.some.inj ((parse_code _).symm.trans ((congrArg parse h).trans (parse_code _)))

def payloadPrefix (rev : List A) (n : Nat) : List (Letter A) :=
  rev.reverse.map Letter.data ++ List.replicate n Letter.pad

theorem scan_sound {h : Head} {rev : List A} {n : Nat}
    {w : List (Letter A)} {ss : List (Slot A)} (e : scan h rev n w = some ss) :
    code ss = Letter.mark h :: (payloadPrefix rev n ++ w) := by
  induction w generalizing h rev n ss with
  | nil =>
    simp only [scan, Option.some.injEq] at e
    subst ss
    simp [code, codeSlot, payloadPrefix]
  | cons a w ih => cases a with
    | mark h' =>
      cases hs : scan h' [] 0 w with
      | none => simp [scan,hs] at e
      | some rs =>
        simp [scan,hs] at e
        subst ss
        have he := ih hs
        simp [payloadPrefix] at he
        change (Letter.mark h :: payloadPrefix rev n) ++ code rs = _
        rw [he]
        simp
    | data v =>
      cases n with
      | zero =>
        have he := ih (by simpa [scan] using e : scan h (v :: rev) 0 w = some ss)
        simpa [payloadPrefix, List.append_assoc] using he
      | succ n => simp [scan] at e
    | pad =>
      have he := ih (by simpa [scan] using e : scan h rev (n+1) w = some ss)
      simpa [payloadPrefix, List.replicate_succ', List.append_assoc] using he

theorem code_parse {w : List (Letter A)} {ss : List (Slot A)}
    (e : parse w = some ss) : code ss = w := by
  cases w with
  | nil =>
    simp [parse] at e
    subst ss
    rfl
  | cons a w =>
    cases a with
    | mark h =>
      have he := scan_sound (by simpa [parse] using e : scan h [] 0 w = some ss)
      simpa [payloadPrefix] using he
    | data _ => simp [parse] at e
    | pad => simp [parse] at e

theorem unique_parse (w : List (Letter A)) (ss : List (Slot A)) :
    parse w = some ss ↔ code ss = w :=
  ⟨code_parse, fun h => h ▸ parse_code ss⟩

#print axioms unique_parse
end BC73Raw

namespace BC73Raw
open Machines

def optionTable (t : Table Q) : Table (Option Q) :=
  let _ := t.eq
  ⟨none :: t.values.map some, fun q => by
    cases q with
    | none => simp
    | some q => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,t.all q,rfl⟩), inferInstance⟩

def boolTable : Table Bool := ⟨[false,true],fun b => by cases b <;> simp,inferInstance⟩

def headTable : Table Head := ⟨[.outside,.begin,.cont],fun b => by cases b <;> simp,inferInstance⟩

abbrev MarkState := Bool × Option Bool

def markedOut (z : MarkState) : Bool := z.1 || z.2.getD false

def markedStep (z : MarkState) (h : Head) (i : Bool) : Option MarkState :=
  match h with
  | .outside => some (markedOut z, none)
  | .begin => some (markedOut z, some i)
  | .cont => z.2.map (fun b => (z.1, some (b && i)))

abbrev ScanState (c i : DFA A) :=
  Option (MarkState × Option (Head × Bool × (c.S × i.S)))

def flush (c i : DFA A) (z : MarkState) :
    Option (Head × Bool × (c.S × i.S)) → Option MarkState
  | none => some z
  | some (h,_,qc,qi) => if c.out qc then markedStep z h (i.out qi) else none

def laneStep (c i : DFA A) (s : ScanState c i) (a : Letter A) : ScanState c i :=
  match s with
  | none => none
  | some (z,slot) =>
    match a,slot with
    | .mark h,_ => (flush c i z slot).map (fun z' => (z', some (h,false,c.init,i.init)))
    | .data a,some (h,false,qc,qi) => some (z,some (h,false,c.step qc a,i.step qi a))
    | .pad,some (h,_,qc,qi) => some (z,some (h,true,qc,qi))
    | _,_ => none

def laneOut (c i : DFA A) (s : ScanState c i) : Bool :=
  (s.bind fun (z,slot) => flush c i z slot).elim false markedOut

def lane (c i : DFA A) : DFA (Letter A) :=
  ⟨_, optionTable (prod (prod boolTable (optionTable boolTable))
      (optionTable (prod headTable (prod boolTable (prod c.tab i.tab))))),
    some ((false,none),none), laneStep c i, laneOut c i⟩

def finishSlot (c i : DFA A) (z : MarkState) (s : Slot A) : Option MarkState :=
  if c.out (s.data.foldl c.step c.init) then
    markedStep z s.head (i.out (s.data.foldl i.step i.init))
  else none

def finishList (c i : DFA A) (z : Option MarkState) (ss : List (Slot A)) : Bool :=
  (ss.foldl (fun k a => k.bind fun z => finishSlot c i z a) z).elim false markedOut

theorem finish_cons (c i : DFA A) (z : MarkState) (a : Slot A) (ss : List (Slot A)) :
    finishList c i (some z) (a::ss) = finishList c i (finishSlot c i z a) ss := rfl

theorem reject_dead (c i : DFA A) (w : List (Letter A)) :
    laneOut c i (w.foldl (laneStep c i) none) = false := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem reject_slots (c i : DFA A) (ss : List (Slot A)) :
    finishList c i none ss = false := by
  induction ss with
  | nil => rfl
  | cons a w ih => exact ih

theorem lane_rule (c i : DFA A) (w : List (Letter A)) (h : Head) (rev : List A)
    (n : Nat) (z : MarkState) :
    laneOut c i (w.foldl (laneStep c i)
      (some (z,some (h,n != 0,rev.reverse.foldl c.step c.init,
        rev.reverse.foldl i.step i.init)))) =
      (scan h rev n w).elim false (finishList c i (some z)) := by
  induction w generalizing h rev n z with
  | nil => simp [laneOut,flush,scan,finish_cons,finishList,finishSlot]
  | cons a w ih =>
    cases a with
    | mark h' =>
      simp only [List.foldl_cons, laneStep, scan]
      change laneOut c i (w.foldl (laneStep c i)
        ((finishSlot c i z ⟨h,rev.reverse,n⟩).map (fun z' => (z', some (h',false,c.init,i.init))))) =
        ((scan h' [] 0 w).map (⟨h,rev.reverse,n⟩ :: ·)).elim false _
      cases e : finishSlot c i z ⟨h,rev.reverse,n⟩ with
      | none =>
        cases s : scan h' [] 0 w <;> simp [s, finish_cons, e, reject_slots, reject_dead]
      | some z' =>
        have hp := ih h' [] 0 z'
        cases s : scan h' [] 0 w <;> simpa [s, finish_cons, e] using hp
    | data a =>
      cases n with
      | zero =>
        simpa [laneStep,scan,List.reverse_cons,List.foldl_append] using ih h (a :: rev) 0 z
      | succ n => simp [laneStep, scan, reject_dead]
    | pad => simpa [laneStep,scan] using ih h rev (n+1) z

theorem lane_ok (c i : DFA A) (w : List (Letter A)) :
    (lane c i).out (w.foldl (lane c i).step (lane c i).init) =
      (parse w).elim false (finishList c i (some (false,none))) := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases a with
    | mark h => exact lane_rule c i w h [] 0 (false,none)
    | data _ => exact reject_dead c i w
    | pad => exact reject_dead c i w

#print axioms lane_ok
end BC73Raw

namespace BC73Raw

def Slot.capacity (s : Slot A) : Nat := s.data.length + s.padding

def markMask : Letter A → Letter Unit
  | .mark _ => .mark .outside
  | _ => .pad

def capacitySlot (s : Slot A) : Slot Unit := ⟨.outside, [], s.capacity⟩

theorem pad_map (n : Nat) : (List.replicate n (Letter.pad : Letter A)).map markMask =
    List.replicate n (Letter.pad : Letter Unit) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, markMask, ih]

theorem data_map (xs : List A) : (xs.map Letter.data).map markMask =
    List.replicate xs.length (Letter.pad : Letter Unit) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.replicate_succ, markMask, ih]

theorem replicate_sum (a : A) (n m : Nat) :
    List.replicate n a ++ List.replicate m a = List.replicate (n+m) a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_add]

theorem mask_slot (s : Slot A) : (codeSlot s).map markMask = codeSlot (capacitySlot s) := by
  simp only [codeSlot,List.cons_append,List.map_cons,markMask,List.map_append,data_map,pad_map,
    replicate_sum,capacitySlot,Slot.capacity,List.map_nil,List.nil_append]

theorem mask_code (ss : List (Slot A)) :
    (code ss).map markMask = code (ss.map capacitySlot) := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    change (codeSlot a ++ code ss).map markMask = codeSlot (capacitySlot a) ++ code (ss.map capacitySlot)
    rw [List.map_append,mask_slot,ih]

theorem map_capacity (ss : List (Slot A)) :
    (ss.map capacitySlot).map Slot.capacity = ss.map Slot.capacity := by
  induction ss with
  | nil => rfl
  | cons a ss ih => simp [List.map_cons,capacitySlot,Slot.capacity] at *

/- Test equality of padded widths without ever storing or computing an unbounded width
   in an automaton: headers must appear at the same positions. -/
theorem aligned (ss : List (Slot A)) (ts : List (Slot B)) :
    (code ss).map markMask = (code ts).map markMask ↔
      ss.map Slot.capacity = ts.map Slot.capacity := by
  rw [mask_code, mask_code]
  constructor
  · intro e
    have e' := congrArg (List.map (Slot.capacity (A := Unit))) (code_inj e)
    simpa only [map_capacity] using e'
  · intro e
    have a {C : Type} (xs : List (Slot C)) :
        xs.map capacitySlot = (xs.map Slot.capacity).map (fun k => (⟨.outside,[],k⟩ : Slot Unit)) := by
      simp [List.map_map, capacitySlot, Function.comp_def]
    rw [a ss,a ts,e]

#print axioms aligned
end BC73Raw
