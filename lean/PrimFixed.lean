import PrimTables
import NoPadding

namespace PrimDFA
set_option maxHeartbeats 1000000
open Machines FixedBlocks

def expand (c : Code A B) (r : Buffer B c.width) (b : B) :
    Sum (Buffer B c.width) (List B) :=
  if h : (r.val ++ [b]).length < c.width then .inl ⟨r.val ++ [b],h⟩ else .inr (r.val ++ [b])

def fixedAction [DecidableEq B] (a : Table A) (c : Code A B)
    (r : Buffer B c.width) (b : B) : Option (Sum (Buffer B c.width) A) :=
  match expand c r b with
  | .inl r' => some (.inl r')
  | .inr bits => (decode c a bits).map Sum.inr

def fixedMove [DecidableEq B] (f : Family P A S) (a : Table A) (c : Code A B)
    (p : P) (s : S × Buffer B c.width) (b : B) : FState S B c.width :=
  match fixedAction a c s.2 b with
  | none => none
  | some (.inl r) => some (s.1,r)
  | some (.inr x) => some (f.step p s.1 x,reset c)

def fixedStep [DecidableEq B] (f : Family P A S) (a : Table A) (c : Code A B)
    (p : P) (s : FState S B c.width) (b : B) : FState S B c.width :=
  s.bind (fun z => fixedMove f a c p z b)

def fixedOut (f : Family P A S) (c : Code A B) (p : P) (s : FState S B c.width) : Bool :=
  s.elim false (fun (s,l) => l.val.isEmpty && f.out p s)

def fixedStates (f : Family P A S) (c : Code A B) (b : Table B) (p : P) :
    List (FState S B c.width) :=
  none :: (f.states p).flatMap (fun s => (short b c.width).values.map (fun r => some (s,r)))

theorem mem_fixed (f : Family P A S) (c : Code A B) (b : Table B) (p : P) (s : S) (v : Buffer B c.width) :
    some (s,v) ∈ fixedStates f c b p ↔ s ∈ f.states p := by
  simp only [fixedStates,List.mem_cons,reduceCtorEq,false_or,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨x,hx,y,_,hm⟩
    cases hm
    exact hx
  · intro h
    exact ⟨s,h,v,(short b c.width).all v,rfl⟩

def fixed (f : Family P A S) (a : Table A) (b : Table B) (c : Code A B) :
    Family P B (FState S B c.width) := by
  letI := b.eq
  refine ⟨fixedStates f c b,fun p => some (f.start p,reset c),
    fixedStep f a c,fixedOut f c,fun p => (mem_fixed ..).mpr (f.start_mem p),?_⟩
  intro p s hs x
  cases s with
  | none => exact List.mem_cons_self
  | some s =>
    change fixedMove f a c p s x ∈ fixedStates f c b p
    have h : s.1 ∈ f.states p := by cases s; exact (mem_fixed ..).mp hs
    cases he : fixedAction a c s.2 x with
    | none => rw [fixedMove,he]; exact List.mem_cons_self
    | some t =>
      cases t with
      | inl r => rw [fixedMove,he]; exact (mem_fixed ..).mpr h
      | inr a' => rw [fixedMove,he]; exact (mem_fixed ..).mpr (f.step_mem _ _ h _)

theorem fixed_action_feed [DecidableEq B] (a : Table A) (c : Code A B)
    (f : S → A → S) (s : S × Buffer B c.width) (b : B) :
    feed a c f (some s) b = match fixedAction a c s.2 b with
      | none => none
      | some (.inl r) => some (s.1,r)
      | some (.inr x) => some (f s.1 x,reset c) := by
  rcases s with ⟨s,r⟩
  simp only [feed,fixedAction,expand]
  split
  · rfl
  · cases h : (decode c a (r.val ++ [b])) <;> simp [h]

def fixedSim (f : Family P A S) (d : P → DFA A) (p : P) (a : Table A) (b : Table B)
    (c : Code A B) (h : Simulates f d p) :
    Simulates (fixed f a b c) (fun z => compiled a b c (d z)) p := by
  letI := b.eq
  let R : FState S B c.width → FState (d p).S B c.width → Prop :=
    fun x y => match x,y with
      | none,none => True
      | some x,some y => h.relate x.1 y.1 ∧ x.2 = y.2
      | _,_ => False
  refine ⟨R,⟨h.init,rfl⟩,?_,?_⟩
  · intro x y v hxy
    cases x <;> cases y <;> try contradiction
    · exact True.intro
    · rename_i x y
      obtain ⟨hx,hy⟩ := hxy
      change R (fixedMove f a c p x v) (feed a c (d p).step (some y) v)
      rw [fixed_action_feed,fixedMove,hy]
      split
      · exact True.intro
      · exact ⟨hx,rfl⟩
      · exact ⟨h.step _ _ _ hx,rfl⟩
  · intro x y hxy
    cases x <;> cases y <;> try contradiction
    · rfl
    · rename_i x y
      obtain ⟨hx,hy⟩ := hxy
      change (x.2.val.isEmpty && f.out p x.1) = (y.2.val.isEmpty && (d p).out y.1)
      rw [hy,h.out _ _ hx]

instance fixedStatePrim [Primcodable S] [Primcodable (Buffer B n)] :
    Primcodable (FState S B n) := inferInstanceAs (Primcodable (Option (S × Buffer B n)))

set_option linter.unusedVariables false in
theorem fixed_prim [Primcodable P] [Primcodable A] [Primcodable B] [Primcodable S]
    (f : Family P A S) [h : FirstOrder f] (a : Table A) (b : Table B) (c : Code A B)
    [Primcodable (Buffer B c.width)] :
    FirstOrder (fixed f a b c) := by
  letI := b.eq
  letI : Primcodable {l : List B // l.length < c.width} := inferInstanceAs (Primcodable (Buffer B c.width))
  letI := finiteTable b
  letI : Fintype (Buffer B c.width) := finiteTable (short b c.width)
  letI : Fintype (Buffer B c.width × B) := finiteTable (prod (short b c.width) b)
  letI : Finite (Buffer B c.width × B) := Finite.of_fintype _
  letI : Finite (Buffer B c.width) := Finite.of_fintype (Buffer B c.width)
  have hl : Primrec (fun s : P × S => (short b c.width).values.map
      (fun r => some (s.2,r))) :=
    Primrec.list_map (Primrec.const _) (Primrec.option_some.comp
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  refine ⟨Primrec.list_cons.comp (Primrec.const none) (Primrec.list_flatMap h.states hl.to₂),
    Primrec.option_some.comp (h.start.pair (Primrec.const _)),?_,?_⟩
  · let input := ((P × FState S B c.width) × B)
    let payload := S × Buffer B c.width
    have aux : Primrec (fun z : input × payload => fixedMove f a c z.1.1.1 z.2 z.1.2) := by
      unfold fixedMove
      let fa (z : Buffer B c.width × B) : Option A :=
        match fixedAction a c z.1 z.2 with
        | some (.inr x) => some x
        | _ => none
      let fb (z : Buffer B c.width × B) : Option (Buffer B c.width) :=
        match fixedAction a c z.1 z.2 with
        | some (.inl x) => some x
        | _ => none
      let key (z : input × payload) := (z.2.2,z.1.2)
      have hk : Primrec key := (Primrec.snd.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst)
      have hfa := (Primrec.dom_fintype fa).comp hk
      have hfb := (Primrec.dom_fintype fb).comp hk
      have hf₁ : Primrec (fun z : input × payload => (fb (key z)).map (fun r => (z.2.1,r))) :=
        Primrec.option_map hfb (((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).to₂)
      let Y := (input × payload) × A
      have hp : Primrec (fun z : Y => z.1.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hq : Primrec (fun z : Y => z.1.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
      have hx : Primrec (fun z : Y => z.2) := Primrec.snd
      have hnext : Primrec (fun z : Y => f.step z.1.1.1.1 z.1.2.1 z.2) :=
        h.step.comp ((hp.pair hq).pair hx)
      have hpair : Primrec (fun z : Y =>
          (f.step z.1.1.1.1 z.1.2.1 z.2,reset c)) :=
        hnext.pair (Primrec.const _)
      have hf₂ : Primrec (fun z : Y =>
          some (f.step z.1.1.1.1 z.1.2.1 z.2,reset c)) :=
        Primrec.option_some.comp hpair
      apply (Primrec.option_casesOn hfa hf₁ hf₂.to₂).of_eq
      intro z
      simp only [fa,fb,key]
      cases hh : fixedAction a c z.2.2 z.1.2 with
      | none => rfl
      | some t => cases t <;> rfl
    exact Primrec.option_bind (Primrec.snd.comp Primrec.fst) aux.to₂
  · change Primrec (fun z : P × FState S B c.width => (fixed f a b c).out z.1 z.2)
    change Primrec (fun z : P × FState S B c.width => Option.elim z.2 false (fun (s,l) => l.val.isEmpty && f.out z.1 s))
    have ht : Primrec (fun z : (P × FState S B c.width) × (S × Buffer B c.width) =>
        z.2.2.val.isEmpty && f.out z.1.1 z.2.1) :=
      ((Primrec.and).comp
        ((Primrec.dom_fintype (fun r : Buffer B c.width => r.val.isEmpty)).comp (Primrec.snd.comp Primrec.snd))
        (h.out.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
    apply (Primrec.option_casesOn Primrec.snd (Primrec.const false) ht.to₂).of_eq
    intro z
    cases z.2 <;> rfl

end PrimDFA
