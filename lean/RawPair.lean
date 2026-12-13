import RawWord

namespace BC73Raw
open Machines

def rawData (s : Slot A) : List (Letter A) :=
  s.data.map Letter.data ++ List.replicate s.padding Letter.pad

def sourceConv : List A → List B → List (Option A × Option B)
  | [], ys => ys.map (fun b => (none,some b))
  | xs, [] => xs.map (fun a => (some a,none))
  | a::xs,b::ys => (some a,some b)::sourceConv xs ys

def rawOpt : Letter A → Option A
  | .data a => some a
  | _ => none

def rawPairOpt (p : Letter A × Letter B) : Option A × Option B :=
  (rawOpt p.1,rawOpt p.2)

theorem to_rawOpt (xs : List A) (n : Nat) :
    (xs.map Letter.data ++ List.replicate n Letter.pad).map rawOpt =
    xs.map some ++ List.replicate n none := by
  simp only [List.map_append]
  congr 1
  · induction xs with
    | nil => rfl
    | cons a xs ih => simp [rawOpt,ih]
  · induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, rawOpt, ih]

theorem map_zip_pair (f : A → C) (g : B → D) (xs : List A) (ys : List B) :
    (xs.zip ys).map (fun (a,b) => (f a,g b)) = (xs.map f).zip (ys.map g) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih => cases ys <;> simp [ih]

theorem source_empty_right (xs : List A) :
    sourceConv xs ([] : List B) = xs.map (fun x => (some x,none)) := by
  cases xs <;> rfl

theorem padded_conv (xs : List A) (ys : List B) (p q : Nat)
    (e : xs.length+p=ys.length+q) :
    (xs.map some ++ List.replicate p none).zip (ys.map some ++ List.replicate q none) =
      sourceConv xs ys ++ List.replicate (min p q) (none,none) := by
  induction xs generalizing ys p q with
  | nil =>
    have hp : p = ys.length+q := by simpa using e
    subst p
    simp only [List.map_nil,List.nil_append,sourceConv]
    have hmin : min (ys.length+q) q = q := by omega
    rw [hmin, ← replicate_sum]
    rw [List.zip_append (by simp)]
    rw [List.zip_replicate]
    have h : (List.replicate ys.length (none : Option A)).zip (ys.map some) =
        ys.map (fun b => (none,some b)) := by
      induction ys with
      | nil => rfl
      | cons b ys ih => simp [List.replicate_succ, ih]
    rw [h, Nat.min_self]
  | cons a xs ih =>
    cases ys with
    | nil =>
      have hq : q = (a::xs).length+p := by simpa using e.symm
      subst q
      simp only [List.map_nil,List.nil_append,source_empty_right]
      have hmin : min p ((a::xs).length+p) = p := by omega
      rw [hmin, ← replicate_sum]
      rw [List.zip_append (by simp)]
      rw [List.zip_replicate]
      have h (ys : List A) : (ys.map some).zip (List.replicate ys.length (none : Option B)) =
          ys.map (fun a => (some a,none)) := by
        induction ys with
        | nil => rfl
        | cons b ys ih => simp [List.replicate_succ, ih]
      rw [h, Nat.min_self]
    | cons b ys =>
      simp only [List.map_cons,List.cons_append,List.zip_cons_cons,sourceConv]
      rw [ih ys p q (by simp at e; omega)]

theorem source_actual (s : Slot A) (t : Slot B) (e : s.capacity=t.capacity) :
    ((rawData s).zip (rawData t)).map rawPairOpt =
      sourceConv s.data t.data ++ List.replicate (min s.padding t.padding) (none,none) := by
  unfold rawData rawPairOpt
  rw [map_zip_pair,to_rawOpt,to_rawOpt]
  exact padded_conv _ _ _ _ e

def rawRelStep (d : DFA (Option A × Option B)) (q : d.S)
    (p : Option A × Option B) : d.S :=
  match p with
  | (none,none) => q
  | _ => d.step q p

theorem rawRel_pad (d : DFA (Option A × Option B)) (q : d.S) (n : Nat) :
    (List.replicate n (none,none)).foldl (rawRelStep d) q = q := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, rawRelStep] using ih

theorem rawRel_source (d : DFA (Option A × Option B)) (q : d.S)
    (xs : List A) (ys : List B) :
    (sourceConv xs ys).foldl (rawRelStep d) q =
    (sourceConv xs ys).foldl d.step q := by
  induction xs generalizing q ys with
  | nil =>
    simp only [sourceConv]
    induction ys generalizing q with
    | nil => rfl
    | cons y ys ih => simpa [rawRelStep] using ih (d.step q (none,some y))
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [source_empty_right]
      change ((xs.map (fun a => (some a,none))).foldl (rawRelStep d) (d.step q (some x,none))) =
        ((xs.map (fun a => (some a,none))).foldl d.step (d.step q (some x,none)))
      simpa only [source_empty_right] using ih (d.step q (some x,none)) []
    | cons y ys => exact ih (d.step q (some x,some y)) ys

theorem rawRel_bridge (d : DFA (Option A × Option B))
    (q : d.S) (s : Slot A) (t : Slot B) (e : s.capacity=t.capacity) :
    ((rawData s).zip (rawData t)).foldl (fun q p => rawRelStep d q (rawPairOpt p)) q =
      (sourceConv s.data t.data).foldl d.step q := by
  rw [← List.foldl_map,source_actual _ _ e,List.foldl_append,rawRel_pad,rawRel_source]

#print axioms source_actual
#print axioms rawRel_bridge

end BC73Raw

namespace BC73Raw
open Machines

abbrev BlockState := Bool × Bool × Bool × Bool × Bool

def blockInit : BlockState := (false,false,false,false,false)

def blockStep (s : BlockState) (h k : Head) (good : Bool) : Option BlockState :=
  let (pa,ca,found,cand,left) := s
  if (h == .cont && !pa) || (k == .cont && !ca) then none else
  let pe := pa && h != .cont
  let ce := ca && k != .cont
  let found := found || (ce && cand && (left || !pe))
  if pe && !found then none else
  let found := if pe || h == .begin then false else found
  let cand := if pe || ce then false else cand
  let left := if pe || ce then false else left
  let cand := if k == .begin then h != .outside else cand
  let left := if k == .begin then h == .cont else left
  let cross := h != .cont && k == .cont
  some (h != .outside,k != .outside,found,!cross && cand && good,!cross && left)

def blockOut (s : BlockState) : Bool :=
  let (pa,_,found,cand,left) := s
  !pa || found || (cand && left)

abbrev PairState (d : DFA (Option A × Option B)) :=
  Option (BlockState × Option (Head × Head × d.S))

def blockTable : Table BlockState :=
  prod boolTable (prod boolTable (prod boolTable (prod boolTable boolTable)))

def pairFlush (d : DFA (Option A × Option B)) (s : BlockState) :
    Option (Head × Head × d.S) → Option BlockState
  | none => some s
  | some (h,k,q) => blockStep s h k (d.out q)

def pairStep (d : DFA (Option A × Option B)) (s : PairState d)
    (col : Letter A × Letter B) : PairState d :=
  match s with
  | none => none
  | some (v,slot) =>
    match col with
    | (.mark h,.mark k) => (pairFlush d v slot).map (fun s => (s, some (h,k,d.init)))
    | (.mark _,_) | (_,.mark _) => none
    | p => slot.map (fun (h,k,q) => (v,some (h,k,rawRelStep d q (rawPairOpt p))))

def pairOut (d : DFA (Option A × Option B)) (s : PairState d) : Bool :=
  (s.bind fun (v,slot) => pairFlush d v slot).elim false blockOut

def pairDFA (d : DFA (Option A × Option B)) : DFA (Letter A × Letter B) :=
  ⟨_,optionTable (prod blockTable (optionTable (prod headTable (prod headTable d.tab)))),
    some (blockInit,none),pairStep d,pairOut d⟩

def isDataCol (a : Letter A) : Bool :=
  match a with
  | .mark _ => false
  | _ => true

theorem payload_only (s : Slot A) (a : Letter A) (e : a ∈ rawData s) :
    isDataCol a = true := by
  rcases List.mem_append.mp e with hd | hp
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd
    rfl
  · have := List.eq_of_mem_replicate hp
    subst a
    rfl

theorem run_pair_data (d : DFA (Option A × Option B)) (v : BlockState) (h k : Head)
    (q : d.S) (cs : List (Letter A × Letter B))
    (only : ∀ p ∈ cs, isDataCol p.1 = true ∧ isDataCol p.2 = true) :
    cs.foldl (pairStep d) (some (v,some (h,k,q))) =
      some (v,some (h,k,cs.foldl (fun a p => rawRelStep d a (rawPairOpt p)) q)) := by
  induction cs generalizing q with
  | nil => rfl
  | cons p cs ih =>
    have hp := only p (by simp)
    have ht := fun a ha => only a (List.mem_cons_of_mem _ ha)
    obtain ⟨x,y⟩ := p
    cases x <;> cases y <;> simp [isDataCol] at hp
    all_goals exact ih _ ht

theorem run_pair_slot (d : DFA (Option A × Option B)) (v : BlockState)
    (s : Slot A) (t : Slot B) (e : s.capacity=t.capacity) :
    ((rawData s).zip (rawData t)).foldl (pairStep d) (some (v,some (s.head,t.head,d.init))) =
       some (v,some (s.head,t.head,(sourceConv s.data t.data).foldl d.step d.init)) := by
  rw [run_pair_data,rawRel_bridge _ _ _ _ e]
  intro p hp
  obtain ⟨x,y⟩ := p
  have hy := List.of_mem_zip hp
  exact ⟨payload_only _ _ hy.1,payload_only _ _ hy.2⟩

def linkedSlot (d : DFA (Option A × Option B)) (v : BlockState) (s : Slot A × Slot B) :
    Option BlockState :=
  blockStep v s.1.head s.2.head (d.out ((sourceConv s.1.data s.2.data).foldl d.step d.init))

def testSlots (d : DFA (Option A × Option B)) (v : Option BlockState) (ss : List (Slot A × Slot B)) : Bool :=
  (ss.foldl (fun v s => v.bind (linkedSlot d · s)) v).elim false blockOut

theorem test_tail (d : DFA (Option A × Option B)) (v : BlockState)
    (s : Slot A × Slot B) (ss : List (Slot A × Slot B)) :
    testSlots d (some v) (s::ss) = testSlots d (linkedSlot d v s) ss := rfl

theorem pair_dead (d : DFA (Option A × Option B)) (ps : List (Letter A × Letter B)) :
    pairOut d (ps.foldl (pairStep d) none) = false := by
  induction ps with
  | nil => rfl
  | cons a ps ih => exact ih

theorem test_dead (d : DFA (Option A × Option B)) (ps : List (Slot A × Slot B)) :
    testSlots d none ps = false := by
  induction ps with
  | nil => rfl
  | cons a ps ih => exact ih

theorem slot_length (s : Slot A) : (codeSlot s).length = s.capacity+1 := by
  simp [codeSlot,Slot.capacity]

theorem code_append (s : Slot A) (ss : List (Slot A)) :
    code (s::ss) = codeSlot s ++ code ss := rfl

theorem test_pair (d : DFA (Option A × Option B)) (ss : List (Slot A)) (ts : List (Slot B))
    (e : ss.map Slot.capacity = ts.map Slot.capacity) (v : BlockState)
    (pre : Option (Head × Head × d.S)) :
    pairOut d (((code ss).zip (code ts)).foldl (pairStep d) (some (v,pre))) =
      testSlots d (pairFlush d v pre) (ss.zip ts) := by
  induction ss generalizing ts v pre with
  | nil => rfl
  | cons s ss ih =>
    cases ts with
    | nil => simp at e
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq] at e
      rw [code_append,code_append,List.zip_append (by rw [slot_length,slot_length,e.1])]
      change pairOut d (((.mark s.head,.mark t.head)::(((rawData s).zip (rawData t)) ++
        (code ss).zip (code ts))).foldl (pairStep d) (some (v,pre))) = _
      rw [List.foldl_cons]
      change pairOut d ((((rawData s).zip (rawData t)) ++ (code ss).zip (code ts)).foldl
        (pairStep d) ((pairFlush d v pre).map fun u => (u,some (s.head,t.head,d.init)))) = _
      cases r : pairFlush d v pre with
      | none =>
        change pairOut d ((((rawData s).zip (rawData t)) ++ (code ss).zip (code ts)).foldl (pairStep d) none) =
          testSlots d none _
        rw [pair_dead,test_dead]
      | some u =>
        change pairOut d ((((rawData s).zip (rawData t)) ++ (code ss).zip (code ts)).foldl (pairStep d)
          (some (u,some (s.head,t.head,d.init)))) = _
        rw [List.foldl_append]
        rw [run_pair_slot _ _ _ _ e.1,ih ts e.2]
        rfl

theorem pair_on_code (d : DFA (Option A × Option B)) (ss : List (Slot A)) (ts : List (Slot B))
    (e : ss.map Slot.capacity = ts.map Slot.capacity) :
    Machines.acc (pairDFA d) ((code ss).zip (code ts)) ↔
      testSlots d (some blockInit) (ss.zip ts) = true := by
  change pairOut d (((code ss).zip (code ts)).foldl (pairStep d) (some (blockInit,none))) = true ↔ _
  rw [test_pair d ss ts e]
  rfl

#print axioms pair_on_code

end BC73Raw

namespace BC73Raw
open Machines

def isSameHead (p : Letter A × Letter B) : Bool :=
  isDataCol p.1 == isDataCol p.2

def maskDFA : DFA (Letter A × Letter B) :=
  ⟨_,boolTable,true,fun a p => a && isSameHead p,id⟩

theorem mask_run (w : List (Letter A × Letter B)) (s : Bool) :
    w.foldl (fun a p => a && isSameHead p) s = (s && w.all isSameHead) := by
  induction w generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih,Bool.and_assoc]

theorem onMask (x : Letter A) (y : Letter B) :
    isSameHead (x,y) = true ↔ markMask x = markMask y := by
  cases x <;> cases y <;> simp [isSameHead,isDataCol, markMask]

theorem mask_exact (x : List (Letter A)) (y : List (Letter B)) (len : x.length=y.length) :
    Machines.acc (maskDFA) (x.zip y) ↔ x.map markMask = y.map markMask := by
  change (x.zip y).foldl (fun a p => a && isSameHead p) true = true ↔ _
  rw [mask_run,Bool.true_and]
  induction x generalizing y with
  | nil =>
    have h : y=[] := List.length_eq_zero_iff.mp (by simpa using len.symm)
    subst y
    simp
  | cons x xs ih =>
    cases y with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,onMask,ih ys len,
        List.map_cons,List.cons.injEq]

def leftDFA (p : DFA A) : DFA (A × B) :=
  ⟨_,p.tab,p.init,fun q a => p.step q a.1,p.out⟩

def rightDFA (p : DFA B) : DFA (A × B) :=
  ⟨_,p.tab,p.init,fun q a => p.step q a.2,p.out⟩

theorem left_ok (p : DFA A) (w : List (A × B)) :
    Machines.acc (leftDFA p) w ↔ Machines.acc p (w.map Prod.fst) := by
  unfold Machines.acc leftDFA
  rw [List.foldl_map]
theorem right_ok (p : DFA B) (w : List (A × B)) :
    Machines.acc (rightDFA p) w ↔ Machines.acc p (w.map Prod.snd) := by
  unfold Machines.acc rightDFA
  rw [List.foldl_map]

def directed (a i : DFA A) (d : DFA (Option A × Option A)) : DFA (Letter A × Letter A) :=
  conj maskDFA (conj (leftDFA (lane a i)) (conj (rightDFA (lane a i)) (pairDFA d)))

theorem lane_as_acc (a i : DFA A) (x : List (Letter A)) :
    Machines.acc (lane a i) x ↔
      ∃ ss, parse x = some ss ∧ finishList a i (some (false,none)) ss = true := by
  unfold Machines.acc
  rw [lane_ok]
  cases e : parse x <;> simp

theorem directed_ok (a i : DFA A) (d : DFA (Option A × Option A))
    (x y : List (Letter A)) (len : x.length=y.length) :
    Machines.acc (directed a i d) (x.zip y) ↔
    ∃ ss ts, parse x = some ss ∧ parse y = some ts ∧
      ss.map Slot.capacity = ts.map Slot.capacity ∧
      finishList a i (some (false,none)) ss = true ∧
      finishList a i (some (false,none)) ts = true ∧
      testSlots d (some blockInit) (ss.zip ts) = true := by
  simp only [directed,both,mask_exact x y len,left_ok,right_ok,
    List.map_fst_zip (Nat.le_of_eq len),List.map_snd_zip (Nat.le_of_eq len.symm),lane_as_acc]
  constructor
  · rintro ⟨m,⟨ss,hs,fs⟩,⟨ts,ht,ft⟩,he⟩
    have hx := code_parse hs
    have hy := code_parse ht
    rw [← hx,← hy] at m he
    have e := (aligned ss ts).mp m
    exact ⟨ss,ts,hs,ht,e,fs,ft,(pair_on_code d ss ts e).mp he⟩
  · rintro ⟨ss,ts,hs,ht,e,fs,ft,he⟩
    have hx := code_parse hs
    have hy := code_parse ht
    refine ⟨?_,⟨ss,hs,fs⟩,⟨ts,ht,ft⟩,?_⟩
    · rw [← hx,← hy]
      exact (aligned ss ts).mpr e
    · rw [← hx,← hy]
      exact (pair_on_code d ss ts e).mpr he

#print axioms directed_ok
end BC73Raw

namespace BC73Raw
open Machines

def disj (p q : DFA A) : DFA A :=
  ⟨_,prod p.tab q.tab,(p.init,q.init),fun s a => (p.step s.1 a,q.step s.2 a),
    fun s => p.out s.1 || q.out s.2⟩

theorem either (p q : DFA A) (w : List A) : acc (disj p q) w ↔ acc p w ∨ acc q w := by
  have h : ∀ s : p.S × q.S,
    w.foldl (fun z a => (p.step z.1 a,q.step z.2 a)) s =
    (w.foldl p.step s.1,w.foldl q.step s.2) := by
    induction w with
    | nil => intro s; rfl
    | cons a w ih => intro s; exact ih _
  simp only [acc,disj,h,Bool.or_eq_true]

def opposite (p : DFA (A × B)) : DFA (B × A) :=
  ⟨_,p.tab,p.init, fun q z => p.step q (z.2,z.1),p.out⟩

theorem swap_map_zip (ys : List B) (xs : List A) :
    (ys.zip xs).map (fun p => (p.2,p.1)) = xs.zip ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih => cases xs <;> simp [ih]

theorem opposite_ok (p : DFA (A × B)) (ys : List B) (xs : List A) :
    acc (opposite p) (ys.zip xs) ↔ acc p (xs.zip ys) := by
  unfold acc opposite
  rw [← swap_map_zip ys xs,List.foldl_map]

def symmetrize (a i : DFA A) (d : DFA (Option A × Option A)) : DFA (Letter A × Letter A) :=
  let p := directed a i d
  disj p (opposite p)

theorem symmetrize_ok (a i : DFA A) (d : DFA (Option A × Option A))
    (x y : List (Letter A)) :
    acc (symmetrize a i d) (x.zip y) ↔
      acc (directed a i d) (x.zip y) ∨ acc (directed a i d) (y.zip x) := by
  rw [symmetrize,either,opposite_ok]

#print axioms symmetrize_ok
end BC73Raw
