import PrimTables
import RawWord

namespace PrimDFA
open Machines BC73Raw
set_option maxHeartbeats 1200000

abbrev LaneMeta (T : Type) := MarkState × Option (Head × Bool × T)
abbrev LaneState (S T : Type) := Option (LaneMeta T × S)

inductive RegOp where | keep | reset | next deriving DecidableEq

def regTable : Table RegOp :=
  ⟨[.keep,.reset,.next],by intro x; cases x <;> simp,inferInstance⟩

def laneControl (c : DFA A) (m : LaneMeta c.S) (letter : Letter A) (accepted : Bool) :
    Option (LaneMeta c.S × RegOp) :=
  let (z,sl) := m
  match letter,sl with
  | .mark h,none => some ((z,some (h,false,c.init)),.reset)
  | .mark h,some (j,_,q) =>
      if c.out q then
        (markedStep z j accepted).map (fun z' => ((z',some (h,false,c.init)),.reset))
      else none
  | .data a,some (j,false,q) => some ((z,some (j,false,c.step q a)),.next)
  | .pad,some (j,_,q) => some ((z,some (j,true,q)),.keep)
  | _,_ => none

def laneDone (c : DFA A) (m : LaneMeta c.S) (accepted : Bool) : Bool :=
  match m with
  | (z,none) => markedOut z
  | (z,some (h,_,q)) =>
    if c.out q then (markedStep z h accepted).elim false markedOut else false

def metaTable (c : DFA A) : Table (LaneMeta c.S) :=
  prod (prod Machines.boolTable (Machines.optionTable Machines.boolTable))
    (Machines.optionTable (prod headTable (prod Machines.boolTable c.tab)))

def letterControlTable (a : Table A) : Table (Letter A) := by
  letI := a.eq
  refine ⟨[.pad] ++ headTable.values.map Letter.mark ++ a.values.map Letter.data,?_,inferInstance⟩
  intro x
  cases x with
  | pad => simp
  | mark h => simp; exact headTable.all _
  | data d => simp; exact a.all _

def laneAdvance (f : Family P A S) (p : P) (s : S) (x : Letter A) (o : RegOp) : S :=
  match o,x with
  | .reset,_ => f.start p
  | .next,.data a => f.step p s a
  | _,_ => s

def moveLane (c : DFA A) (f : Family P A S) (p : P) (s : LaneMeta c.S × S) (x : Letter A) :
    LaneState S c.S :=
  (laneControl c s.1 x (f.out p s.2)).map
    (fun (m,o) => (m,laneAdvance f p s.2 x o))

def laneStates (c : DFA A) (f : Family P A S) (p : P) : List (LaneState S c.S) :=
  none :: (f.states p).flatMap (fun r => (metaTable c).values.map (fun m => some (m,r)))

theorem lane_mem (c : DFA A) (f : Family P A S) (p : P) (m : LaneMeta c.S) (s : S) :
    some (m,s) ∈ laneStates c f p ↔ s ∈ f.states p := by
  simp only [laneStates,List.mem_cons,reduceCtorEq,false_or,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,hh,_,_,h⟩
    cases h
    exact hh
  · exact fun h => ⟨_,h,_,(metaTable c).all _,rfl⟩

def seedLane (c : DFA A) (f : Family P A S) : Family P (Letter A) (LaneState S c.S) := by
  refine ⟨laneStates c f,fun p => some (((false,none),none),f.start p),
    fun p s x => s.bind (fun z => moveLane c f p z x),
    fun p s => s.elim false (fun (m,r) => laneDone c m (f.out p r)),
    fun p => (lane_mem ..).mpr (f.start_mem p),?_⟩
  intro p s hs x
  cases s with
  | none => exact List.mem_cons_self
  | some s =>
    have h : s.2 ∈ f.states p := by cases s; exact (lane_mem ..).mp hs
    change moveLane c f p s x ∈ laneStates c f p
    unfold moveLane
    cases hc : laneControl c s.1 x (f.out p s.2) with
    | none => exact List.mem_cons_self
    | some t =>
      rcases t with ⟨m,o⟩
      apply (lane_mem ..).mpr
      cases o <;> cases x <;> first | exact h | exact f.start_mem p | exact f.step_mem _ _ h _

def laneRel (c i : DFA A) (R : S → i.S → Prop) (r : LaneState S c.S) (s : ScanState c i) : Prop :=
  match r,s with
  | none,none => True
  | some ((m,none),_),some (m',none) => m = m'
  | some ((m,some (j,b,q)),k),some (m',some (j',b',q',k')) => m = m' ∧ j = j' ∧ b = b' ∧ q = q' ∧ R k k'
  | _,_ => False

def laneSim (c : DFA A) (f : Family P A S) (d : P → DFA A) (p : P) (h : Simulates f d p) :
    Simulates (seedLane c f) (fun z => lane c (d z)) p := by
  refine ⟨laneRel c (d p) h.relate,rfl,?_,?_⟩
  · rintro (_|⟨⟨m,_|⟨j,b,q⟩⟩,k⟩) (_|⟨m',_|⟨j',b',q',k'⟩⟩) x hh <;> try contradiction
    · exact True.intro
    · change m = m' at hh
      subst m'
      cases x
      · exact ⟨rfl,rfl,rfl,rfl,h.init⟩
      · exact True.intro
      · exact True.intro
    · change m = m' ∧ j = j' ∧ b = b' ∧ q = q' ∧ h.relate k k' at hh
      rcases hh with ⟨rfl,rfl,rfl,rfl,hh⟩
      have ho := h.out _ _ hh
      cases x with
      | mark z =>
        change laneRel c (d p) h.relate (moveLane c f p ((m,some (j,b,q)),k) (.mark z))
          (laneStep c (d p) (some (m,some (j,b,q,k'))) (.mark z))
        simp only [moveLane,laneControl,laneStep,flush,ho]
        split
        · cases markedStep m j ((d p).out k')
          · exact True.intro
          · exact ⟨rfl,rfl,rfl,rfl,h.init⟩
        · exact True.intro
      | data x =>
        cases b
        · exact ⟨rfl,rfl,rfl,rfl,h.step _ _ x hh⟩
        · exact True.intro
      | pad => exact ⟨rfl,rfl,rfl,rfl,hh⟩
  · rintro (_|⟨⟨m,_|⟨j,b,q⟩⟩,k⟩) (_|⟨m',_|⟨j',b',q',k'⟩⟩) hh <;> try contradiction
    · rfl
    · change m = m' at hh
      subst m'
      rfl
    · change m = m' ∧ j = j' ∧ b = b' ∧ q = q' ∧ h.relate k k' at hh
      rcases hh with ⟨rfl,rfl,rfl,rfl,hh⟩
      change laneDone c (m,some (j,b,q)) (f.out p k) =
        laneOut c (d p) (some (m,some (j,b,q,k')))
      simp only [laneDone,laneOut,flush,Option.bind_some,h.out _ _ hh]
      by_cases ht : c.out q = true <;> simp [ht]


def bumpLetter (x : Letter A) (o : RegOp) : Option A :=
  match o,x with | .next,.data a => some a | _,_ => none

def doReset (o : RegOp) : Bool := match o with | .reset => true | _ => false

theorem advance_prim [Primcodable P] [Primcodable A] [Primcodable S]
    (f : Family P A S) [h : FirstOrder f] (alphabet : Table A)
    [Primcodable (Letter A)] [Primcodable RegOp] :
    Primrec (fun x : (P × S) × (Letter A × RegOp) => laneAdvance f x.1.1 x.1.2 x.2.1 x.2.2) := by
  letI : Fintype (Letter A × RegOp) := finiteTable (prod (letterControlTable alphabet) regTable)
  letI : Finite (Letter A × RegOp) := Finite.of_fintype _
  letI : Fintype RegOp := finiteTable regTable
  letI : Finite RegOp := Finite.of_fintype _
  let Input := (P × S) × (Letter A × RegOp)
  have hb : Primrec (fun x : Input => doReset x.2.2) :=
    (Primrec.dom_fintype doReset).comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec (fun x : Input => bumpLetter x.2.1 x.2.2) :=
    (Primrec.dom_fintype (fun x : Letter A × RegOp => bumpLetter x.1 x.2)).comp Primrec.snd
  have hn : Primrec (fun x : Input × A => f.step x.1.1.1 x.1.1.2 x.2) :=
    h.step.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hs : Primrec (fun x : Input => f.start x.1.1) :=
    h.start.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec (fun x : Input => x.1.2) := Primrec.snd.comp Primrec.fst
  apply (Primrec.cond hb hs (Primrec.option_casesOn hd hk hn.to₂)).of_eq
  intro x
  obtain ⟨⟨p,s⟩,l,o⟩ := x
  cases o <;> cases l <;> rfl

theorem lane_prim [Primcodable P] [Primcodable A] [Primcodable S]
    (c : DFA A) (f : Family P A S) [h : FirstOrder f] (alphabet : Table A)
    [Primcodable (LaneMeta c.S)] [Primcodable (Letter A)] [Primcodable RegOp] :
    FirstOrder (seedLane c f) := by
  letI : Fintype (LaneMeta c.S × Letter A × Bool) :=
    finiteTable (prod (metaTable c) (prod (letterControlTable alphabet) Machines.boolTable))
  letI : Finite (LaneMeta c.S × Letter A × Bool) := Finite.of_fintype _
  letI : Fintype (LaneMeta c.S × Bool) := finiteTable (prod (metaTable c) Machines.boolTable)
  letI : Finite (LaneMeta c.S × Bool) := Finite.of_fintype _
  let M := LaneMeta c.S
  have hl : Primrec (fun z : P × S => (metaTable c).values.map (fun m => some (m,z.2))) :=
    Primrec.list_map (Primrec.const _) (Primrec.option_some.comp
      (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to₂
  refine ⟨Primrec.list_cons.comp (Primrec.const none) (Primrec.list_flatMap h.states hl.to₂),
    Primrec.option_some.comp ((Primrec.const _).pair h.start),?_,?_⟩
  · let Input := (P × LaneState S c.S) × Letter A
    let Live := Input × (M × S)
    have hout : Primrec (fun z : Live => f.out z.1.1.1 z.2.2) :=
      h.out.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)
    have hc : Primrec (fun z : Live => laneControl c z.2.1 z.1.2 (f.out z.1.1.1 z.2.2)) :=
      (Primrec.dom_fintype (fun z : M × Letter A × Bool => laneControl c z.1 z.2.1 z.2.2)).comp
        ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.fst).pair hout))
    let Change := Live × (M × RegOp)
    have hp : Primrec (fun z : Change => z.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hr : Primrec (fun z : Change => z.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hx : Primrec (fun z : Change => z.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have ho : Primrec (fun z : Change => z.2.2) := Primrec.snd.comp Primrec.snd
    have hn : Primrec (fun z : Change =>
        (z.2.1,laneAdvance f z.1.1.1.1 z.1.2.2 z.1.1.2 z.2.2)) :=
      (Primrec.fst.comp Primrec.snd).pair
        ((advance_prim f alphabet).comp ((hp.pair hr).pair (hx.pair ho)))
    have hm : Primrec (fun z : Live => moveLane c f z.1.1.1 z.2 z.1.2) :=
      Primrec.option_map hc hn.to₂
    exact Primrec.option_bind (Primrec.snd.comp Primrec.fst) hm.to₂
  · let Input := P × LaneState S c.S
    have hm : Primrec (fun z : Input × (M × S) => laneDone c z.2.1 (f.out z.1.1 z.2.2)) :=
      (Primrec.dom_fintype (fun z : M × Bool => laneDone c z.1 z.2)).comp
        ((Primrec.fst.comp Primrec.snd).pair
          (h.out.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    change Primrec (fun z : Input => (seedLane c f).out z.1 z.2)
    exact (Primrec.option_casesOn Primrec.snd (Primrec.const false) hm.to₂).of_eq (fun z => by cases z.2 <;> rfl)

end PrimDFA
