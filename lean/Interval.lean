import RawPair

namespace BC73Raw

/- An independently indexed monitor.  The position stored in t is the next
slot index.  Each saved begin position predates t.  Only the latest
successfully completed child begin is needed, since all prior child
intervals already ended strictly before t. -/
structure IndexState where
  t : Nat
  parent : Option Nat
  child : Option (Nat × Bool)
  last : Option Nat

def indexInit : IndexState := ⟨0,none,none,none⟩

def IndexState.valid (s : IndexState) : Prop :=
  (∀ p, s.parent=some p → p<s.t) ∧
  (∀ c g, s.child=some (c,g) → c<s.t) ∧
  (∀ l, s.last=some l → l<s.t) ∧
  (∀ c g l, s.child=some (c,g) → s.last=some l → l<c)

def oldGood (s : IndexState) (p : Nat) : Bool :=
  s.last.any (fun l => decide (p ≤ l))

def endGood (s : IndexState) (p : Nat) : Bool :=
  s.child.any (fun (c,g) => decide (p < c) && g)

def indexOut (s : IndexState) : Bool :=
  s.parent.elim true (fun p => oldGood s p || endGood s p)

def newPar (s : IndexState) : Head → Option Nat
  | .outside => none
  | .begin => some s.t
  | .cont => s.parent

def newChild (s : IndexState) (g : Bool) : Head → Option (Nat × Bool)
  | .outside => none
  | .begin => some (s.t,g)
  | .cont => s.child.map (fun (c,b) => (c,b && g))

def newLast (s : IndexState) (k : Head) : Option Nat :=
  if k == .cont then s.last else
  match s.child with
  | some (c,true) => some c
  | _ => s.last

def legalCont (s : IndexState) (h k : Head) : Bool :=
  (h != .cont || s.parent.isSome) && (k != .cont || s.child.isSome)

def legalClose (s : IndexState) (h k : Head) : Bool :=
  if h == .cont then true else
  s.parent.elim true (fun p => oldGood s p || (k != .cont && endGood s p))

def indexUpdate (s : IndexState) (h k : Head) (g : Bool) : IndexState :=
  ⟨s.t+1,newPar s h,newChild s g k,newLast s k⟩

def indexStep (s : IndexState) (h k : Head) (g : Bool) : Option IndexState :=
  if legalCont s h k && legalClose s h k then some (indexUpdate s h k g) else none

def currentOk (s : IndexState) (p : Nat) : Bool :=
  s.child.any (fun (c,g) => decide (p ≤ c) && g)

def indexCompress (s : IndexState) : BlockState :=
  (s.parent.isSome,s.child.isSome,s.parent.any (oldGood s),
   s.parent.any (currentOk s),s.parent.any (endGood s))

def compress (s : BlockState) : BlockState :=
  let (pa,ca,found,cand,left) := s
  (pa,ca,found,cand,cand && left)

theorem init_ok : indexInit.valid := by
  simp [indexInit,IndexState.valid]

theorem update_ok (s : IndexState) (h k : Head) (g : Bool) (v : s.valid) :
    (indexUpdate s h k g).valid := by
  obtain ⟨t,p,c,l⟩ := s
  cases p <;> cases c with
  | none => cases l <;> cases h <;> cases k <;> simp [indexUpdate,newPar,newChild,newLast,IndexState.valid] at * <;> omega
  | some c => obtain ⟨c,b⟩ := c
              cases l <;> cases b <;> cases h <;> cases k <;>
                simp [indexUpdate,newPar,newChild,newLast,IndexState.valid] at * <;> omega

theorem index_end (s : IndexState) :
    blockOut (indexCompress s) = indexOut s := by
  obtain ⟨t,p,c,l⟩ := s
  cases p with
  | none => rfl
  | some p =>
    cases c with
    | none => simp [blockOut,indexCompress,indexOut,currentOk,endGood,oldGood,Option.any]
    | some c =>
      obtain ⟨c,g⟩ := c
      have hh : (decide (p ≤ c) && decide (p < c)) = decide (p < c) := by
        by_cases h : p < c
        · simp [h,Nat.le_of_lt h]
        · simp [h]
      cases g <;>
        simp [blockOut,indexCompress,indexOut,currentOk,endGood,oldGood,Option.any,hh]

theorem compress_out (s : BlockState) : blockOut (compress s) = blockOut s := by
  obtain ⟨p,c,f,q,l⟩ := s
  cases q <;> rfl

theorem compress_transition (s : BlockState) (h k : Head) (g : Bool) :
    (blockStep (compress s) h k g).map compress = (blockStep s h k g).map compress := by
  obtain ⟨p,c,f,q,l⟩ := s
  cases p <;> cases c <;> cases f <;> cases q <;> cases l <;>
    cases h <;> cases k <;> cases g <;> rfl

theorem compress_index (s : IndexState) :
    compress (indexCompress s) = indexCompress s := by
  obtain ⟨t,p,c,l⟩ := s
  cases p with
  | none => rfl
  | some p =>
    cases c with
    | none => rfl
    | some c =>
      obtain ⟨c,g⟩ := c
      have hh : (decide (p ≤ c) && decide (p < c)) = decide (p < c) := by
        by_cases h : p < c
        · simp [h,Nat.le_of_lt h]
        · simp [h]
      cases g <;> simp [compress,indexCompress,currentOk,endGood,Option.any,hh]

set_option maxHeartbeats 18000000 in
theorem index_step (s : IndexState) (h k : Head) (g : Bool) (v : s.valid) :
    (blockStep (indexCompress s) h k g).map compress =
      (indexStep s h k g).map indexCompress := by
  obtain ⟨t,p,c,l⟩ := s
  cases c with
  | none =>
    cases p <;> cases l <;> cases h <;> cases k <;> cases g <;>
      simp [indexUpdate,newPar,newChild,newLast, IndexState.valid, indexStep,
        legalCont,legalClose,indexCompress,currentOk,endGood,oldGood, Option.any, blockStep,compress,bne,BEq.beq] at * <;>
      (repeat (split <;> simp_all [compress, Nat.not_lt, Nat.not_le])) <;>
      (try simp_all [Bool.eq_iff_iff, Nat.not_lt, Nat.not_le]) <;> omega
  | some cb =>
    obtain ⟨c,b⟩ := cb
    cases p <;> cases l <;> cases h <;> cases k <;> cases g <;> cases b <;>
      simp [indexUpdate,newPar,newChild,newLast, IndexState.valid, indexStep,
        legalCont,legalClose,indexCompress,currentOk,endGood,oldGood, Option.any, blockStep,compress,bne,BEq.beq] at * <;>
      (repeat (split <;> simp_all [compress, Nat.not_lt, Nat.not_le])) <;>
      (try simp_all [Bool.eq_iff_iff, Nat.not_lt, Nat.not_le]) <;> omega

abbrev HeadTriple := Head × Head × Bool

def callBlock (s : Option BlockState) (a : HeadTriple) : Option BlockState :=
  s.bind (fun z => blockStep z a.1 a.2.1 a.2.2)

def callIndex (s : Option IndexState) (a : HeadTriple) : Option IndexState :=
  s.bind (fun z => indexStep z a.1 a.2.1 a.2.2)

theorem fold_dead_block (w : List HeadTriple) : w.foldl callBlock none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem fold_dead_index (w : List HeadTriple) : w.foldl callIndex none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem index_fold_core (w : List HeadTriple) (z : BlockState) (s : IndexState)
    (v : s.valid) (h : compress z = indexCompress s) :
    (w.foldl callBlock (some z)).map compress =
    (w.foldl callIndex (some s)).map indexCompress := by
  induction w generalizing z s with
  | nil => exact congrArg some h
  | cons a w ih =>
    obtain ⟨p,c,g⟩ := a
    have step : (blockStep z p c g).map compress =
        (indexStep s p c g).map indexCompress := by
      rw [← compress_transition, h,index_step s p c g v]
    simp only [List.foldl_cons, callBlock, callIndex, Option.some_bind]
    cases zb : blockStep z p c g <;> cases zs : indexStep s p c g <;> rw [zb,zs] at step
    · rw [fold_dead_block,fold_dead_index]
      rfl
    · contradiction
    · contradiction
    · have validNext : _ := update_ok s p c g v
      unfold indexStep at zs
      split at zs
      · cases zs
        exact ih _ _ validNext (Option.some.inj step)
      · contradiction

theorem index_fold (w : List HeadTriple) :
    (w.foldl callBlock (some blockInit)).map compress =
    (w.foldl callIndex (some indexInit)).map indexCompress :=
  index_fold_core w blockInit indexInit init_ok rfl

theorem index_monitor (w : List HeadTriple) :
    (w.foldl callBlock (some blockInit)).elim false blockOut =
    (w.foldl callIndex (some indexInit)).elim false indexOut := by
  have h := index_fold w
  cases e : w.foldl callBlock (some blockInit) <;>
    cases f : w.foldl callIndex (some indexInit) <;> rw [e,f] at h
  · rfl
  · contradiction
  · contradiction
  · simp only [Option.elim]
    rw [← index_end, ← Option.some.inj h, compress_out]

#print axioms index_monitor

def witnessedHead (d : Machines.DFA (Option A × Option B)) (p : Slot A × Slot B) : HeadTriple :=
  (p.1.head, p.2.head, d.out ((sourceConv p.1.data p.2.data).foldl d.step d.init))

theorem indexed_slots (d : Machines.DFA (Option A × Option B)) (w : List (Slot A × Slot B)) :
    testSlots d (some blockInit) w =
    ((w.map (witnessedHead d)).foldl callIndex (some indexInit)).elim false indexOut := by
  rw [← index_monitor,List.foldl_map]
  rfl

#print axioms indexed_slots

end BC73Raw
