import RawWord

namespace BC73Raw
open Machines

structure Stuff (A : Type) where
  data : List A
  pads : Nat

def Stuff.withHead (u : Stuff A) (h : Head) : Slot A := ⟨h,u.data,u.pads⟩

inductive Segment (A : Type) where
  | outside (u : Stuff A)
  | block (first : Stuff A) (rest : List (Stuff A))

def Segment.slots : Segment A → List (Slot A)
  | .outside u => [u.withHead .outside]
  | .block u us => u.withHead .begin :: us.map (·.withHead .cont)

def Segment.inDomain (c : DFA A) : Segment A → Bool
  | .outside u => c.out (u.data.foldl c.step c.init)
  | .block u us => c.out (u.data.foldl c.step c.init) &&
      us.all (fun v => c.out (v.data.foldl c.step c.init))

def Segment.hasSeed (i : DFA A) : Segment A → Bool
  | .outside _ => false
  | .block u us => i.out (u.data.foldl i.step i.init) &&
      us.all (fun v => i.out (v.data.foldl i.step i.init))

abbrev Groups (A : Type) := List (Segment A)

def layoutSlots (gs : Groups A) : List (Slot A) := gs.flatMap Segment.slots

def laneFold (c i : DFA A) (z : Option MarkState) (ss : List (Slot A)) :
    Option MarkState := ss.foldl (fun k a => k.bind fun z => finishSlot c i z a) z

theorem lane_fold_fail (c i : DFA A) (ss : List (Slot A)) :
    laneFold c i none ss = none := by
  induction ss with
  | nil => rfl
  | cons a ss ih => exact ih

theorem lane_cont (c i : DFA A) (us : List (Stuff A)) (b f : Bool) :
    laneFold c i (some (f,some b)) (us.map (·.withHead .cont)) =
      if us.all (fun v => c.out (v.data.foldl c.step c.init)) then
        some (f,some (b && us.all (fun v => i.out (v.data.foldl i.step i.init))))
      else none := by
  induction us generalizing b with
  | nil => simp [laneFold]
  | cons a us ih =>
    simp only [List.map_cons,List.all_cons]
    change laneFold c i (finishSlot c i (f,some b) (a.withHead .cont)) _ = _
    cases h : c.out (a.data.foldl c.step c.init)
    · simp [h,finishSlot,Stuff.withHead,lane_fold_fail]
    · rw [show finishSlot c i (f,some b) (a.withHead .cont) =
        some (f,some (b && i.out (a.data.foldl i.step i.init))) by simp [finishSlot,h,Stuff.withHead,markedStep]]
      simp [ih,h,Bool.and_assoc]

theorem lane_segment (c i : DFA A) (g : Segment A) (z : MarkState) :
    (laneFold c i (some z) g.slots).map markedOut =
      if g.inDomain c then some (markedOut z || g.hasSeed i) else none := by
  cases g with
  | outside u =>
    change (finishSlot c i z (u.withHead .outside)).map markedOut = _
    cases h : c.out (u.data.foldl c.step c.init) <;>
      simp [h,finishSlot,Stuff.withHead,markedStep,markedOut,Segment.inDomain,Segment.hasSeed]
  | block u us =>
    change (laneFold c i (finishSlot c i z (u.withHead .begin)) (us.map (·.withHead .cont))).map markedOut = _
    cases h : c.out (u.data.foldl c.step c.init)
    · simp [h,finishSlot,Stuff.withHead,lane_fold_fail,Segment.inDomain]
    · rw [show finishSlot c i z (u.withHead .begin) =
        some (markedOut z,some (i.out (u.data.foldl i.step i.init))) by simp [finishSlot,h,Stuff.withHead,markedStep]]
      rw [lane_cont]
      cases hh : us.all (fun v => c.out (v.data.foldl c.step c.init)) <;>
        simp [h,hh, markedOut,Segment.inDomain,Segment.hasSeed]

theorem lane_layout (c i : DFA A) (gs : Groups A) (z : MarkState) :
    (laneFold c i (some z) (layoutSlots gs)).map markedOut =
      if gs.all (Segment.inDomain c) then
        some (markedOut z || gs.any (Segment.hasSeed i)) else none := by
  induction gs generalizing z with
  | nil => simp [laneFold,layoutSlots]
  | cons g gs ih =>
    change ((g.slots ++ layoutSlots gs).foldl
      (fun k a => k.bind fun z => finishSlot c i z a) (some z)).map markedOut = _
    rw [List.foldl_append]
    change (laneFold c i (laneFold c i (some z) g.slots) (layoutSlots gs)).map markedOut = _
    have hg := lane_segment c i g z
    cases e : laneFold c i (some z) g.slots with
    | none =>
      rw [e] at hg
      have hm : g.inDomain c = false := by cases h : g.inDomain c <;> simp_all
      simp [e,hm,lane_fold_fail]
    | some z' =>
      rw [e] at hg
      have hm : g.inDomain c = true := by cases h : g.inDomain c <;> simp_all
      have hseed : markedOut z' = (markedOut z || g.hasSeed i) := by simpa [hm] using hg
      simp [e,hm,ih,hseed,Bool.or_assoc]

theorem lane_layout_ok (c i : DFA A) (gs : Groups A) :
    Machines.acc (lane c i) (code (layoutSlots gs)) ↔
      gs.all (Segment.inDomain c) = true ∧ gs.any (Segment.hasSeed i) = true := by
  unfold Machines.acc
  rw [lane_ok,parse_code]
  change (laneFold c i (some (false,none)) (layoutSlots gs)).elim false markedOut = true ↔ _
  have h := lane_layout c i gs (false,none)
  cases e : laneFold c i (some (false,none)) (layoutSlots gs) with
  | none =>
    rw [e] at h
    cases g : gs.all (Segment.inDomain c) <;> simp_all
  | some z =>
    rw [e] at h
    cases g : gs.all (Segment.inDomain c) <;> simp_all [markedOut]

#print axioms lane_layout_ok
end BC73Raw

namespace BC73Raw
open Machines

def Slot.stuff (s : Slot A) : Stuff A := ⟨s.data,s.padding⟩

def putOpen (op : Option (Stuff A × List (Stuff A))) (gs : Groups A) : Groups A :=
  op.elim gs (fun (u,us) => Segment.block u us :: gs)

def openSlots (op : Option (Stuff A × List (Stuff A))) : List (Slot A) :=
  layoutSlots (putOpen op [])

theorem prependOpen (op : Option (Stuff A × List (Stuff A))) (gs : Groups A) :
    layoutSlots (putOpen op gs) = openSlots op ++ layoutSlots gs := by
  cases op with
  | none => rfl
  | some b => cases b <;> simp [openSlots,putOpen,layoutSlots]

theorem slots_snoc (u x : Stuff A) (us : List (Stuff A)) :
    openSlots (some (u,us ++ [x])) =
    openSlots (some (u,us)) ++ [x.withHead .cont] := by
  simp [openSlots,putOpen,layoutSlots,Segment.slots]

theorem fold_cons (c i : DFA A) (z : MarkState) (a : Slot A) (ss : List (Slot A)) :
    laneFold c i (some z) (a::ss) = laneFold c i (finishSlot c i z a) ss := rfl

theorem layout_of_lane (c i : DFA A) (ss : List (Slot A)) (z : MarkState)
    (op : Option (Stuff A × List (Stuff A))) (active : z.2.isSome = op.isSome)
    (successful : (laneFold c i (some z) ss).isSome = true) :
    ∃ gs, layoutSlots gs = openSlots op ++ ss := by
  induction ss generalizing z op with
  | nil => exact ⟨putOpen op [],by simp [openSlots]⟩
  | cons s ss ih =>
    rw [fold_cons] at successful
    cases sd : c.out (s.data.foldl c.step c.init)
    · simp [finishSlot,sd,lane_fold_fail] at successful
    · let k := i.out (s.data.foldl i.step i.init)
      cases sh : s.head with
      | outside =>
        have step : finishSlot c i z s = some (markedOut z,none) := by
          simp [finishSlot,sd,sh,markedStep]
        rw [step] at successful
        obtain ⟨gs,hg⟩ := ih (markedOut z,none) none rfl successful
        refine ⟨putOpen op (Segment.outside s.stuff :: gs),?_⟩
        rw [prependOpen]
        have hs : s.stuff.withHead .outside = s := by cases s; simp_all [Slot.stuff,Stuff.withHead]
        simp [layoutSlots, Segment.slots,hs,openSlots,putOpen] at hg ⊢
        simpa [layoutSlots, Segment.slots,hs,openSlots,putOpen] using
          congrArg (fun t => openSlots op ++ s :: t) hg
      | begin =>
        have step : finishSlot c i z s = some (markedOut z,some k) := by
          simp [finishSlot,sd,sh,markedStep,k]
        rw [step] at successful
        obtain ⟨gs,hg⟩ := ih (markedOut z,some k) (some (s.stuff,[])) rfl successful
        refine ⟨putOpen op gs,?_⟩
        rw [prependOpen,hg]
        have hs : s.stuff.withHead .begin = s := by cases s; simp_all [Slot.stuff,Stuff.withHead]
        simp [openSlots,putOpen,layoutSlots,Segment.slots,hs]
      | cont =>
        obtain ⟨f,b⟩ := z
        cases b with
        | none => simp [finishSlot,sd,sh,markedStep,lane_fold_fail] at successful
        | some b =>
          have step : finishSlot c i (f,some b) s = some (f,some (b && k)) := by
            simp [finishSlot,sd,sh,markedStep,k]
          rw [step] at successful
          cases op with
          | none => simp at active
          | some p =>
            obtain ⟨u,us⟩ := p
            obtain ⟨gs,hg⟩ := ih (f,some (b && k)) (some (u,us ++ [s.stuff])) rfl successful
            have hs : s.stuff.withHead .cont = s := by cases s; simp_all [Slot.stuff,Stuff.withHead]
            exact ⟨gs,by rw [hg,slots_snoc,hs,List.append_assoc]; rfl⟩

theorem lane_all_layouts (c i : DFA A) (w : List (Letter A)) :
    Machines.acc (lane c i) w ↔
      ∃ gs : Groups A, code (layoutSlots gs) = w ∧
        gs.all (Segment.inDomain c) = true ∧ gs.any (Segment.hasSeed i) = true := by
  constructor
  · intro h
    have h' := h
    unfold Machines.acc at h
    rw [lane_ok] at h
    cases e : parse w with
    | none => simp [e] at h
    | some ss =>
      have hs : (laneFold c i (some (false,none)) ss).isSome = true := by
        cases e' : laneFold c i (some (false,none)) ss
        · have hbad : finishList c i (some (false,none)) ss = false := by
            change (laneFold c i (some (false,none)) ss).elim false markedOut = _
            rw [e']; rfl
          simp [e,hbad] at h
        · rfl
      obtain ⟨gs,hg⟩ := layout_of_lane c i ss (false,none) none rfl hs
      have he : code (layoutSlots gs) = w := by
        rw [hg]
        exact code_parse e
      exact ⟨gs,he,(lane_layout_ok c i gs).mp (he ▸ h')⟩
  · rintro ⟨gs,rfl,hg,hi⟩
    exact (lane_layout_ok c i gs).mpr ⟨hg,hi⟩

#print axioms lane_all_layouts
end BC73Raw
