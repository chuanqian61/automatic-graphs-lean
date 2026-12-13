import PrimFixed
namespace PrimFeed
open Machines PrimDFA FixedBlocks
variable {A B Q : Type}

set_option maxHeartbeats 800000

/-- Fixed-width decoding preserves primitive-recursive scans, including infinite registers. -/
theorem feed_prim [Primcodable Q] [Primcodable A] [Primcodable B]
    [DecidableEq B] (a : Table A) (b : Table B) (c : Code A B) 
    [Primcodable (Buffer B c.width)] (f : Q → A → Q) (hf : Primrec₂ f) :
    Primrec₂ (feed a c f) := by
  letI : Fintype (Buffer B c.width × B) := finiteTable (prod (short b c.width) b)
  letI : Finite (Buffer B c.width × B) := Finite.of_fintype _
  let X := (FState Q B c.width × B)
  let Z := X × Q × Buffer B c.width
  let fa (z : Buffer B c.width × B) : Option A :=
    match fixedAction a c z.1 z.2 with
    | some (.inr x) => some x
    | _ => none
  let fb (z : Buffer B c.width × B) : Option (Buffer B c.width) :=
    match fixedAction a c z.1 z.2 with
    | some (.inl x) => some x
    | _ => none
  let key (z : Z) := (z.2.2,z.1.2)
  have hk : Primrec key := (Primrec.snd.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst)
  have hfa := (Primrec.dom_fintype fa).comp hk
  have hfb := (Primrec.dom_fintype fb).comp hk
  have hf₁ : Primrec (fun z : Z => (fb (key z)).map (fun r => (z.2.1,r))) :=
    Primrec.option_map hfb (((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).to₂)
  have hf₂ : Primrec (fun z : Z × A => some (f z.1.2.1 z.2,reset c)) :=
    Primrec.option_some.comp ((hf.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).pair
      (Primrec.const _))
  have aux : Primrec (fun z : Z => feed a c f (some z.2) z.1.2) := by
    apply (Primrec.option_casesOn hfa hf₁ hf₂.to₂).of_eq
    intro z
    simp only [fa,fb,key,fixed_action_feed]
    cases h : fixedAction a c z.2.2 z.1.2 with
    | none => rfl
    | some u => cases u <;> rfl
  have h : Primrec (fun z : X => z.1.bind (fun y => feed a c f (some y) z.2)) :=
    Primrec.option_bind Primrec.fst aux.to₂
  exact (h.of_eq (g := fun z => feed a c f z.1 z.2) (by rintro ⟨q,b⟩; cases q <;> rfl)).to₂

def read (a : Table A) (b : Table B) (c : Code A B) (f : Q → A → Q) (q : Q)
    (xs : List B) : Q :=
  letI := b.eq
  (xs.foldl (feed a c f) (some (q,reset c))).elim q Prod.fst

theorem read_prim [Primcodable Q] [Primcodable A] [Primcodable B]
    (a : Table A) (b : Table B) (c : Code A B) (f : Q → A → Q) (q : Q)
    (hf : Primrec₂ f) : Primrec (read a b c f q) := by
  letI := b.eq
  letI : Primcodable (Buffer B c.width) := primTable (short b c.width)
  have hl : Primrec (fun xs : List B => xs.foldl (feed a c f) (some (q,reset c))) :=
    Primrec.list_foldl Primrec.id (Primrec.const _)
      ((feed_prim a b c f hf).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.option_casesOn hl (Primrec.const q) (Primrec.fst.comp Primrec.snd).to₂).of_eq
  intro xs
  unfold read
  cases xs.foldl (feed a c f) (some (q,reset c)) <;> rfl

theorem read_encoded (a : Table A) (b : Table B) (c : Code A B) (f : Q → A → Q) (q : Q)
    (xs : List A) : read a b c f q (encode c xs) = xs.foldl f q := by
  letI := b.eq
  unfold read
  rw [run_encoding]
  rfl
#print axioms read_prim
end PrimFeed
