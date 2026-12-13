import FCArcFraction
import FCStrong

namespace FCArc
open Machines SerializedReductions RawScanners PrimDFA FCNormalize
set_option maxHeartbeats 400000

local instance ele : DecidableEq (lex Machines.boolTable).S := (lex Machines.boolTable).tab.eq
local instance pel : Primcodable (lex Machines.boolTable).S := inferInstanceAs (Primcodable (Option Bool))
local instance fel : Fintype (lex Machines.boolTable).S := inferInstanceAs (Fintype (Option Bool))

def compiler := merge (static Input (lex Machines.boolTable)) FCNormalize.product (· && ·)
abbrev pair := Machines.prod Machines.boolTable Machines.boolTable

noncomputable def actual (p : Input) :=
  FCBinary.image pair compiler (link Machines.boolTable) p
noncomputable def number (n : ℕ) :=
  FCBinary.number pair compiler (link Machines.boolTable) (decoded n)

theorem primitive : Primrec number := by
  have hd : Primrec decoded := Primrec.option_getD.comp PrimParse.flatPair_prim (Primrec.const _)
  letI hl := select_pr Machines.boolTable Prod.fst Prod.fst Primrec.fst
  letI hr := select_pr Machines.boolTable Prod.fst Prod.snd Primrec.fst
  letI he := select_pr binaryPairs Prod.snd liftPair Primrec.snd
  haveI : FirstOrder FCNormalize.product := by unfold FCNormalize.product; infer_instance
  haveI : FirstOrder compiler := by unfold compiler; infer_instance
  exact (FCBinary.number_prim pair compiler (link Machines.boolTable)).comp hd

theorem indexed (n : ℕ) : NatCodec.interpretGraph (number n) = some (actual (decoded n)) :=
  FCBinary.parse _ _ _ _

theorem compiled (p : Input) (z : W Bool) :
    acc (castFamily compiler p) z ↔ acc (arc Machines.boolTable (vertex (parse p)) (edge (parse p))) z := by
  have h := mergeSim _ _ _ _ p (· && ·) (static_sim (lex Machines.boolTable) p) (simulate p)
  have hc : acc (castFamily compiler p) z ↔
      acc (conj (lex Machines.boolTable) (filtered (parse p))) z := sim_correct _ _ _ h z
  rw [hc,both,filtered,both,both,arc,both,both,both,BC73Raw.left_ok,BC73Raw.right_ok,
       preMap_ok,preMap_ok,preMap_ok,preMap_ok]
  exact ⟨fun ⟨l,t,x,y⟩ => ⟨x,y,l,t⟩,fun ⟨x,y,l,t⟩ => ⟨l,t,x,y⟩⟩

theorem actual_v (p : Input) (w : List Bool) :
    acc (vertex (actual p)) w ↔ acc (V Machines.boolTable (vertex (parse p)) (edge (parse p))) w := by
  rw [actual,FCBinary.word_exact,vert]
  exact exists_congr fun _ => and_congr (compiled _ _) Iff.rfl

theorem actual_e (p : Input) (w : List (PadPair Bool)) :
    acc (edge (actual p)) w ↔ acc (E Machines.boolTable) w := FCBinary.edge_exact .. 

theorem congruent {v₁ v₂ : DFA Bool} {e₁ e₂ : DFA (PadPair Bool)}
    (hv : ∀ x, acc v₁ x ↔ acc v₂ x) (he : ∀ w, acc e₁ w ↔ acc e₂ w) :
    (ScopeEnd.simpleOn v₂ e₂ → ScopeEnd.simpleOn v₁ e₁) ∧
    (Equal v₂ e₂ → Equal v₁ e₁) ∧
    (finiteColor v₁ e₁ ↔ finiteColor v₂ e₂) ∧ (regularColor v₁ e₁ ↔ regularColor v₂ e₂) ∧
    (∀ g, SafeAt v₂ e₂ g → SafeAt v₁ e₁ g) ∧ (FractionFour v₂ e₂ → FractionFour v₁ e₁) := by
  let f := fun x : Vert v₁ => (⟨x.val,(hv _).mp x.property⟩ : Vert v₂)
  have hh (x y) (h : Adj v₁ e₁ x y) : Adj v₂ e₂ (f x) (f y) := (he _).mp h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [ScopeEnd.simpleOn,hv,he,imp_self]
  · simp only [Equal,hv,he,imp_self]
  · simp only [finiteColor,properColor,hv,he]
  · simp only [regularColor,colorCover,hv,he]
  · intro g hg n x w hn
    exact hg n _ (FCGirth.mapWalk _ hh w) hn
  · intro h I hi c
    obtain ⟨Ω,t,pos,keep,ind,co⟩ := h I (f ∘ c)
    exact ⟨Ω,t,pos,keep,fun w i j h => ind w i j (hh _ _ h),co⟩

structure Promise (g : GraphImage) (m : ℕ) : Prop where
  simple : ScopeEnd.simpleOn (vertex g) (edge g)
  equal : Equal (vertex g) (edge g)
  odd : SafeAt (vertex g) (edge g) m
  four : FractionFour (vertex g) (edge g)

theorem transfer (n : ℕ) (g : GraphImage)
    (hp : NatCodec.interpretGraph n = some g)
    (hs : ScopeEnd.simpleOn (vertex g) (edge g)) (hl : Equal (vertex g) (edge g)) :
    (NatCodec.natFC (number n) ↔ NatCodec.natFC n) ∧
    (NatCodec.natRC (number n) ↔ NatCodec.natRC n) ∧
    (∀ m, SafeAt (vertex g) (edge g) m → Promise (actual (decoded n)) m) := by
  have hv := actual_v (decoded n)
  rw [decoded_exact n g hp] at hv
  obtain ⟨s,l,f,c,o,b⟩ := congruent hv (actual_e (decoded n))
  obtain ⟨s',l',f',c',o',b'⟩ := arc_transfer Machines.boolTable _ _ hs hl
  simp only [NatCodec.natFC,NatCodec.natRC,hp,indexed,Option.some.injEq,exists_eq_left']
  exact ⟨f.trans f',c.trans c',fun m hm => ⟨s s',l l',o m (o' m hm),b b'⟩⟩

theorem fixed (x y : Input) : (actual x).edges = (actual y).edges := rfl

theorem lift {r i n : ℕ} {g : GraphImage} (h : FCComplete.Profile r i g)
    (d : NatCodec.interpretGraph n = some g) :
    (NatCodec.natFC (number n) ↔ NatCodec.natFC n) ∧
    Promise (actual (decoded n)) (2*r+1) := by
  have hs : ScopeEnd.simpleOn (vertex g) (edge g) :=
    ⟨fun x hx => h.irreflexive ⟨x,hx⟩,fun x y hx hy =>
     ⟨h.symm ⟨x,hx⟩ ⟨y,hy⟩,h.symm ⟨y,hy⟩ ⟨x,hx⟩⟩⟩
  have ht := transfer n g d hs (fun x y _ _ => h.equalLength x y)
  exact ⟨ht.1,ht.2.2 _ h.odd⟩

theorem hardness (r : ℕ) (hr : 2 ≤ r) :
    ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage),
      Primrec index ∧ (∀ e, (im e).edges = (im 0).edges) ∧
      (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
      (∀ e, Promise (im e) (2*r+1)) ∧ (∀ e, FCFIN.FIN e ↔ NatCodec.natFC (index e)) := by
  obtain ⟨f,g,hf,_,hg,hp,hm⟩ := FCComplete.reduction r hr
  refine ⟨ (fun i => number (f i)),fun e => actual (decoded (f e)),primitive.comp hf,?_,?_,?_,?_⟩
  · intro i; exact fixed (decoded (f i)) (decoded (f 0))
  · intro i; exact indexed (f i)
  · intro i; exact (lift (hp i) (hg i)).2
  · intro i; exact (hm i).trans (lift (hp i) (hg i)).1.symm

#print axioms primitive
#print axioms transfer
#print axioms hardness
end FCArc
