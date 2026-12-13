import PrimClique

set_option maxHeartbeats 70000

namespace PrimFiniteColor
open Machines
abbrev Word := List Bool
abbrev Flat := PrimWire.Flat

open PrimClique (allWords allWords_prim word_range graph_parse)

def domain (g : Flat × Nat) := (allWords g.2).filter (PrimConvolution.vertex g.1)

theorem domain_prim : Primrec domain :=
  PrimListOps.filter (allWords_prim.comp Primrec.snd)
    (PrimConvolution.vertex_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

def wIdx (l : List Word) (w : Word) :=
  @List.idxOf Word (@instBEqOfDecidableEq Word inferInstance) w l

def assignment (p : Nat × List Word × List Nat) (w : Word) :=
  ((p.2.2[wIdx p.2.1 w]?).getD 0) % (p.1+1)

abbrev AssignmentInput := (Nat × List Word × List Nat) × Word

theorem assignment_index_prim : Primrec (fun p : AssignmentInput => wIdx p.1.2.1 p.2) := by
  let ix : Word → List Word → Nat := fun w l => wIdx l w
  have h : Primrec₂ ix := Primrec.list_idxOf
  have hw : Primrec (fun p : AssignmentInput => p.2) := Primrec.snd
  have hl : Primrec (fun p : AssignmentInput => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  exact h.comp hw hl

theorem assignment_prim : Primrec₂ assignment := by
  have hs : Primrec (fun p : AssignmentInput => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hget : Primrec (fun p : AssignmentInput => p.1.2.2[wIdx p.1.2.1 p.2]?) :=
    Primrec.list_getElem?.comp hs assignment_index_prim
  have hn : Primrec (fun p : AssignmentInput => (p.1.2.2[wIdx p.1.2.1 p.2]?).getD 0) :=
    Primrec.option_getD.comp hget (Primrec.const 0)
  have hm : Primrec (fun p : AssignmentInput => p.1.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.nat_mod.comp hn hm

def colorCheck (p : Flat × Nat × List Word × List Nat) :=
  p.2.2.1.all (fun u => p.2.2.1.all (fun w =>
    !PrimConvolution.edge p.1 u w ||
      decide (assignment p.2 u ≠ assignment p.2 w)))

theorem colorCheck_prim : Primrec colorCheck := by
  unfold colorCheck
  have hl : Primrec (fun p : Flat × Nat × List Word × List Nat => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  apply PrimListOps.all hl
  have hp : Primrec (fun z : (Flat × Nat × List Word × List Nat) × Word =>
      z.1.2.2.1.all (fun w =>
      !PrimConvolution.edge z.1.1 z.2 w ||
        decide (assignment z.1.2 z.2 ≠ assignment z.1.2 w))) := by
    apply PrimListOps.all (hl.comp Primrec.fst)
    have hargs : Primrec (fun z : ((Flat × Nat × List Word × List Nat) × Word) × Word =>
        (z.1.1.1,z.1.2,z.2)) :=
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
    have e := PrimConvolution.edge_prim.comp hargs
    have u : Primrec (fun z : ((Flat × Nat × List Word × List Nat) × Word) × Word =>
        assignment z.1.1.2 z.1.2) :=
      assignment_prim.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)
    have w : Primrec (fun z : ((Flat × Nat × List Word × List Nat) × Word) × Word =>
        assignment z.1.1.2 z.2) :=
      assignment_prim.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    have ne : PrimrecPred (fun z : ((Flat × Nat × List Word × List Nat) × Word) × Word =>
        assignment z.1.1.2 z.1.2 ≠ assignment z.1.1.2 z.2) :=
      PrimrecPred.not (Primrec.eq.comp u w)
    refine Primrec₂.of_eq (Primrec.cond e ne (Primrec.const true)).to₂ ?_
    rintro ⟨p,u⟩ w
    cases PrimConvolution.edge p.1 u w <;> rfl
  exact hp.to₂

def valid (p : Flat × Flat × Nat × Nat) := 
  let l := domain (p.1,p.2.2.2)
  (PrimRowWidth.payload (p.2.2.1+1,l.length)).any (fun xs =>
    colorCheck ⟨p.2.1,p.2.2.1,l,xs⟩)

theorem valid_prim : Primrec valid := by
  unfold valid
  let l := domain ∘ (fun p : Flat × Flat × Nat × Nat => (p.1,p.2.2.2))
  have hL : Primrec l := domain_prim.comp (Primrec.fst.pair
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hk : Primrec (fun p : Flat × Flat × Nat × Nat => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact PrimListOps.any
    (PrimRowWidth.payload_prim.comp ((Primrec.succ.comp hk).pair (Primrec.list_length.comp hL)))
    (colorCheck_prim.comp (((Primrec.fst.comp Primrec.snd).comp Primrec.fst).pair
      ((hk.comp Primrec.fst).pair ((hL.comp Primrec.fst).pair Primrec.snd)))).to₂


theorem domain_correct (d : Flat) (n : Nat) (w : Word) :
    w ∈ domain (d,n) ↔ w.length ≤ n ∧ acc (deserializeDFA boolTable (PrimWire.asImage d)) w := by
  unfold domain
  rw [List.mem_filter,word_range,PrimConvolution.vertex_correct]

theorem valid_correct (v e : Flat) (k n : Nat) :
    valid (v,e,k,n) = true ↔ ∃ f : Word → Fin (k+1),
      properOn (deserializeDFA boolTable (PrimWire.asImage v))
        (deserializeDFA SerializedReductions.binaryPairs (PrimWire.asImage e)) n f := by
  unfold valid colorCheck
  simp only [List.any_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq]
  let l := domain (v,n)
  constructor
  · rintro ⟨xs,_,h⟩
    let f : Word → Fin (k+1) := fun w => ⟨assignment (k,l,xs) w,Nat.mod_lt _ (by omega)⟩
    refine ⟨f,?_⟩
    intro u w hu hw hvu hvw he hEq
    have eh := (PrimConvolution.edge_correct e u w).mpr he
    have hu' := (domain_correct v n u).mpr ⟨hu,hvu⟩
    have hw' := (domain_correct v n w).mpr ⟨hw,hvw⟩
    have z := h u hu' w hw'
    rw [eh] at z
    exact (z.resolve_left Bool.noConfusion) (congrArg Fin.val hEq)
  · rintro ⟨f,hf⟩
    let xs := l.map (fun a => (f a).val)
    refine ⟨xs,(PrimRowWidth.payload_exact ..).mpr ⟨by simp [xs,l],?_⟩,?_⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact (f y).isLt
    · have assigned (w : Word) (hw : w ∈ l) : assignment (k,l,xs) w = (f w).val := by
        unfold assignment xs
        change (((List.map (fun a => (f a).val) l)[wIdx l w]?).getD 0) % (k+1) = _
        rw [List.getElem?_map,wIdx,List.getElem?_idxOf hw]
        exact Nat.mod_eq_of_lt (f w).isLt
      intro u hu w hw
      by_cases h : PrimConvolution.edge e u w = true
      · apply Or.inr
        rw [assigned u hu, assigned w hw]
        have h' := (PrimConvolution.edge_correct e u w).mp h
        obtain ⟨hu1,hu2⟩ := (domain_correct v n u).mp hu
        obtain ⟨hw1,hw2⟩ := (domain_correct v n w).mp hw
        exact fun hE => (hf u w hu1 hw1 hu2 hw2 h') (Fin.ext hE)
      · exact Or.inl (by cases hx : PrimConvolution.edge e u w <;> simp_all)

def test (p : Nat × Nat × Nat) : Bool :=
  ((PrimParse.flatPair p.1).map (fun (v,e) => valid (v,e,p.2.1,p.2.2))).getD false

theorem test_prim : Primrec test := by
  unfold test
  apply Primrec.option_getD.comp _ (Primrec.const false)
  exact Primrec.option_map (PrimParse.flatPair_prim.comp Primrec.fst)
    ((valid_prim.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst)))).to₂)


theorem test_correct (code k n : Nat) :
    test (code,k,n) = true ↔ NatUpper.testFC code k n = true := by
  unfold test NatUpper.testFC
  rw [graph_parse]
  cases h : PrimParse.flatPair code with
  | none => rfl
  | some pair =>
    obtain ⟨v,e⟩ := pair
    change valid (v,e,k,n) = true ↔
      localColorValid boolTable (deserializeDFA boolTable (PrimWire.asImage v))
        (deserializeDFA SerializedReductions.binaryPairs (PrimWire.asImage e)) k n = true
    exact (valid_correct v e k n).trans ((localColorValid_correct ..).symm)

theorem fc_sigmaTwo : A07Standard.SigmaTwo NatCodec.natFC := by
  refine ⟨test,test_prim.to_comp,?_⟩
  intro c
  rw [NatUpper.nat_fc_alternation]
  exact exists_congr (fun k => forall_congr' (fun n => (test_correct c k n).symm))

end PrimFiniteColor
#print axioms PrimFiniteColor.fc_sigmaTwo
