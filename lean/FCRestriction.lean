import FCFixedOrdinary
import StandardBCL

namespace FCRestriction
set_option maxHeartbeats 220000
open Machines SerializedReductions FCGirth FCUniversalLift FCFixedOrdinary A07Standard
abbrev Word := List Bool
abbrev Pair := PrimWire.Flat × PrimWire.Flat
abbrev Trial := Word × Word × List Word
def graph (p : Pair) : GraphImage := ⟨PrimWire.asImage p.1,PrimWire.asImage p.2⟩
def arc (p : Pair) (x y : Word) :=
  PrimConvolution.vertex p.1 x && PrimConvolution.vertex p.1 y && PrimConvolution.edge p.2 x y
theorem arc_prim : Primrec (fun z : Pair × Word × Word => arc z.1 z.2.1 z.2.2) := by
  have v := Primrec.fst.comp (Primrec.fst (α:=Pair) (β:=Word × Word))
  have x := Primrec.fst.comp (Primrec.snd (α:=Pair) (β:=Word × Word))
  have y := Primrec.snd.comp (Primrec.snd (α:=Pair) (β:=Word × Word))
  have he : Primrec (fun z : Pair × Word × Word => (z.1.2,z.2)) :=
    (Primrec.snd.comp Primrec.fst).pair Primrec.snd
  have hh := Primrec.and.comp (Primrec.and.comp (PrimConvolution.vertex_prim.comp v x)
    (PrimConvolution.vertex_prim.comp v y)) (PrimConvolution.edge_prim.comp he)
  exact hh

theorem arc_exact (p : Pair) (x y : Word) :
    arc p x y = true ↔ acc (vertex (graph p)) x ∧ acc (vertex (graph p)) y ∧
      acc (edge (graph p)) (zipPad x y) := by
  simp only [arc, Bool.and_eq_true,and_assoc,PrimConvolution.vertex_correct,PrimConvolution.edge_correct]
  rfl

def chain (p : Pair) (a : Word) (l : List Word) : Word × Bool :=
  l.foldr (fun x t => (x,t.2 && arc p t.1 x)) (a,PrimConvolution.vertex p.1 a)

private theorem fold_prim {T W B : Type} [Primcodable T] [Primcodable W] [Primcodable B]
    {src : T → B} {x : T → W} {ls : T → List W}
    {r : B → W → W → Bool} {valid : B → W → Bool}
    (hr : Primrec (fun z : B × W × W => r z.1 z.2.1 z.2.2))
    (hv : Primrec₂ valid) (hs : Primrec src) (hx : Primrec x) (hl : Primrec ls) :
    Primrec (fun z : T => (ls z).foldr (fun a t => (a,t.2 && r (src z) t.1 a))
      (x z,valid (src z) (x z))) := by
  have he : Primrec (fun z : T × W × W × Bool => (src z.1,z.2.2.1,z.2.1)) :=
    (hs.comp Primrec.fst).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.snd))
  have ht := (Primrec.fst.comp (Primrec.snd (α:=T) (β:=W × W × Bool))).pair
    (Primrec.and.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (hr.comp he))
  exact Primrec.list_foldr hl (hx.pair (hv.comp hs hx)) ht.to₂

theorem chain_prim : Primrec (fun z : Pair × Trial => chain z.1 z.2.1 z.2.2.2) := by
  have hv : Primrec₂ (fun p : Pair => PrimConvolution.vertex p.1) :=
    (PrimConvolution.vertex_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hh := fold_prim (r:=arc) arc_prim hv (Primrec.fst (α:=Pair) (β:=Trial))
    (Primrec.fst.comp (Primrec.snd (α:=Pair) (β:=Trial)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Pair) (β:=Trial))))
  exact hh.of_eq (fun _ => rfl)

theorem encodeWalk (p : Pair) {n : ℕ} {x y : Vert (graph p)}
    (w : Walk (Adj (graph p)) n x y) :
    ∃ l : List Word, l.length = n ∧ chain p x.val l = (y.val,true) := by
  induction w with
  | nil x =>
    refine ⟨[],rfl,?_⟩
    have hx := (PrimConvolution.vertex_correct p.1 x.val).mpr x.property
    simp [chain,hx]
  | @step n a b c w e ih =>
    obtain ⟨l,hl,hh⟩ := ih
    refine ⟨c.val::l,by simp [hl],?_⟩
    have hc := (arc_exact p b.val c.val).mpr ⟨b.property,c.property,e⟩
    change (c.val,(chain p a.val l).2 && arc p (chain p a.val l).1 c.val) = _
    rw [hh]
    simp [hc]

theorem decodeWalk (p : Pair) (x : Word) (l : List Word)
    (h : (chain p x l).2 = true) :
    ∃ a b : Vert (graph p), a.val = x ∧ b.val = (chain p x l).1 ∧
      Walk (Adj (graph p)) l.length a b := by
  induction l with
  | nil =>
    let a : Vert (graph p) := ⟨x,(PrimConvolution.vertex_correct p.1 x).mp h⟩
    exact ⟨a,a,rfl,rfl,.nil _⟩
  | cons z l ih =>
    obtain ⟨hl,hz⟩ := Bool.and_eq_true _ _ |>.mp
      (show ((chain p x l).2 && arc p (chain p x l).1 z) = true from h)
    obtain ⟨a,b,rfl,hb,w⟩ := ih hl
    obtain ⟨_,hc,he⟩ := (arc_exact ..).mp hz
    rw [←hb] at he
    exact ⟨a,⟨z,hc⟩,rfl,rfl,.step w he⟩

def pass (r : ℕ) (p : Pair) (t : Trial) : Bool :=
  let c := chain p t.1 t.2.2
  PrimClique.witness (p.1,p.2,2) &&
    (!arc p t.1 t.2.1 || decide (t.1.length = t.2.1.length)) &&
    (!arc p t.1 t.2.1 || arc p t.2.1 t.1) &&
    (!(c.2 && decide (c.1 = t.1) && decide (t.2.2.length % 2 = 1)) ||
      decide (2*r+1 ≤ t.2.2.length))

theorem pass_prim (r : ℕ) : Primrec₂ (pass r) := by
  have hx := Primrec.fst.comp (Primrec.snd (α:=Pair) (β:=Trial))
  have hy := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Pair) (β:=Trial)))
  have hl := Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Pair) (β:=Trial))))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (PrimClique.witness_prim.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.const 2))))
    (Primrec.or.comp (Primrec.not.comp (arc_prim.comp (Primrec.fst.pair (hx.pair hy))))
      (Primrec.eq.comp (Primrec.list_length.comp hx) (Primrec.list_length.comp hy))))
    (Primrec.or.comp (Primrec.not.comp (arc_prim.comp (Primrec.fst.pair (hx.pair hy))))
      (arc_prim.comp (Primrec.fst.pair (hy.pair hx)))))
    (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp
      (Primrec.and.comp (Primrec.snd.comp chain_prim)
        (Primrec.eq.comp (Primrec.fst.comp chain_prim) hx))
      (Primrec.eq.comp (Primrec.nat_mod.comp hl (Primrec.const 2)) (Primrec.const 1))))
      (Primrec.nat_le.comp (Primrec.const (2*r+1)) hl))).to₂

theorem spec {r : ℕ} (hr : 2 ≤ r) (p : Pair) :
    (∀ t, pass r p t = true) ↔ Structural r (graph p) := by
  simp only [pass,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    PrimClique.witness_correct]
  constructor
  · intro h
    have symm : ∀ x y, Adj (graph p) x y → Adj (graph p) y x := by
      intro x y he
      have h' := (h (x.val,y.val,[])).1.2
      have hx := (arc_exact p _ _).mpr ⟨x.property,y.property,he⟩
      have hy := h'.resolve_left (by rw [hx]; exact Bool.noConfusion)
      exact ((arc_exact p y.val x.val).mp hy).2.2
    have safe : Safe (Adj (graph p)) (2*r+1) := by
      intro n x w hn
      obtain ⟨l,rfl,hl⟩ := encodeWalk p w
      have h' := (h (x.val,[],l)).2
      simp [hl,hn] at h'
      exact h'
    refine ⟨?_,symm,?_,safe,?_,?_⟩
    · intro x y he
      have hp := (h (x.val,y.val,[])).1.1.2
      have hx := (arc_exact p x.val y.val).mpr ⟨x.property,y.property,he⟩
      exact hp.resolve_left (by rw [hx]; exact Bool.noConfusion)
    · intro x he
      have := safe 1 x (.step (.nil x) he) rfl
      omega
    · obtain ⟨w,hv,he⟩ := (h ([],[],[])).1.1.1
      let f : Fin 2 → Vert (graph p) := fun i => ⟨w i,hv i⟩
      refine ⟨f,?_,?_⟩
      · intro i j hh
        have eq : w i = w j := congrArg Subtype.val hh
        rcases lt_trichotomy i j with hl | heq | hg
        · exact False.elim ((he i j hl).1 eq)
        · exact heq
        · exact False.elim ((he j i hg).1 eq.symm)
      · intro i j hij
        rcases lt_or_gt_of_ne hij with hl | hg
        · exact (he i j hl).2
        · exact symm _ _ (he j i hg).2
    · rintro m ⟨w,_,hw⟩
      by_contra hh
      let a : Fin m := ⟨0,by omega⟩
      let b : Fin m := ⟨1,by omega⟩
      let c : Fin m := ⟨2,by omega⟩
      have h3 := safe 3 (w a) (.step (.step (.step (.nil _) (hw a b (by simp [a,b])))
        (hw b c (by simp [b,c]))) (hw c a (by simp [c,a]))) rfl
      omega
  · rintro ⟨hl,hs,_,hg,⟨w,hw,he⟩,_⟩ ⟨x,y,l⟩
    refine ⟨⟨⟨⟨fun i => (w i).val,fun i => (w i).property,?_⟩,?_⟩,?_⟩,?_⟩
    · intro i j hij
      have h := ne_of_lt hij
      exact ⟨fun eq => h (hw (Subtype.ext eq)),he i j h⟩
    · cases he' : arc p x y
      · exact Or.inl rfl
      · obtain ⟨hx,hy,hxy⟩ := (arc_exact p x y).mp he'
        exact Or.inr (hl ⟨x,hx⟩ ⟨y,hy⟩ hxy)
    · cases h' : arc p x y
      · exact Or.inl rfl
      · obtain ⟨hx,hy,hxy⟩ := (arc_exact p x y).mp h'
        exact Or.inr ((arc_exact p y x).mpr ⟨hy,hx,hs ⟨x,hx⟩ ⟨y,hy⟩ hxy⟩)
    · by_cases h : (chain p x l).2 = true ∧ (chain p x l).1 = x ∧ l.length % 2 = 1
      · obtain ⟨a,b,ha,hb,w⟩ := decodeWalk p x l h.1
        have e : b = a := Subtype.ext (hb.trans (h.2.1.trans ha.symm))
        subst b
        exact Or.inr (hg _ _ w h.2.2)
      · left
        simp only [Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,decide_eq_false_iff_not]
        exact fun hh h' => h ⟨hh.1,hh.2,h'⟩

end FCRestriction
