import StandardBC73
import CliqueShort
import PrimClique

namespace PrimClique
open Machines BCLSize A07Standard
set_option maxHeartbeats 750000

def bound (p : Flat × Flat × Nat) : Nat := limB (p.1.1+1) (p.2.1.1+1) p.2.2

theorem bound_prim : Primrec bound :=
  limB_prim.comp ((Primrec.succ.comp (Primrec.fst.comp Primrec.fst)).pair
    ((Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
      (Primrec.snd.comp Primrec.snd)))

theorem bound_eq (v e : Flat) (k : Nat) :
    limB (vv v).tab.values.length (ee e).tab.values.length k = bound (v,e,k) := by
  change limB (List.finRange (v.1+1)).length (List.finRange (e.1+1)).length k = _
  rw [List.length_finRange,List.length_finRange]
  rfl

def witness (p : Flat × Flat × Nat) : Bool :=
  (tuples (bound p,p.2.2)).any (fun l => check (p.1,p.2.1,l))

theorem witness_prim : Primrec witness :=
  PrimListOps.any (tuples_prim.comp (bound_prim.pair (Primrec.snd.comp Primrec.snd)))
    (check_prim.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).to₂

theorem witness_correct (v e : Flat) (k : Nat) :
    witness (v,e,k) = true ↔ ∃ ws : Fin k → Word, tupleClique (vv v) (ee e) ws := by
  unfold witness
  simp only [List.any_eq_true,tuples_correct,check_correct]
  constructor
  · rintro ⟨l,⟨rfl,_⟩,hh⟩
    exact ⟨l.get,hh⟩
  · intro h
    obtain ⟨w, hw, hb⟩ := BCLSize.lim boolTable (vv v) (ee e) k h
    rw [bound_eq] at hb
    refine ⟨List.ofFn w,⟨List.length_ofFn,?_⟩,?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact hb i
    · constructor
      · intro i
        rw [List.get_ofFn]
        exact hw.1 _
      · intro i j hj
        rw [List.get_ofFn,List.get_ofFn]
        exact hw.2 _ _ hj

def test (p : Nat × Nat) : Bool :=
  ((PrimParse.flatPair p.1).map (fun (v,e) => !witness (v,e,p.2+1))).getD false

theorem test_prim : Primrec test := by
  unfold test
  apply Primrec.option_getD.comp _ (Primrec.const false)
  apply Primrec.option_map (PrimParse.flatPair_prim.comp Primrec.fst)
  have ht : Primrec (fun p : (Nat × Nat) × Flat × Flat => witness (p.2.1,p.2.2,p.1.2+1)) :=
    witness_prim.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))))
  refine Primrec₂.of_eq (Primrec.cond ht (Primrec.const false) (Primrec.const true)).to₂ ?_
  rintro ⟨_,n⟩ ⟨v,e⟩
  change (bif witness (v,e,n+1) then false else true) = (!witness (v,e,n+1))
  cases witness (v,e,n+1) <;> rfl

theorem test_correct (code n : Nat) :
    test (code,n) = true ↔ NatUpper.testBCL code n = true := by
  unfold test NatUpper.testBCL
  rw [graph_parse]
  cases h : PrimParse.flatPair code with
  | none => rfl
  | some pair =>
    obtain ⟨v,e⟩ := pair
    change (!witness (v,e,n+1)) = true ↔
      (!hasClique boolTable (vv v) (ee e) (n+1)) = true
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, witness_correct,hasClique_correct]

def cert : Certificate NatCodec.natBCL where
  test code n := test (code,n)
  testComputable := test_prim.to_comp.to₂
  characterize code := by
    rw [NatUpper.nat_bcl_search]
    exact exists_congr (fun n => (test_correct code n).symm)

theorem bcl_sigma_complete : SigmaOneComplete NatCodec.natBCL :=
  sigma_from_source cert StandardBC73.toBCL

theorem unbounded_pi_complete : PiOneComplete (fun n => ¬ NatCodec.natBCL n) :=
  pi_complement_from_source cert StandardBC73.toBCL

#print axioms bcl_sigma_complete
#print axioms unbounded_pi_complete
end PrimClique
