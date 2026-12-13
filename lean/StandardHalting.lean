import Mathlib.Computability.Halting

namespace A07Standard
open Encodable Denumerable
open Nat.Partrec (Code)

def query (n : Nat) : Part Nat := Code.eval (ofNat Code n) 0

def halts (n : Nat) : Prop := (query n).Dom

theorem query_partrec : Partrec query :=
  Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)

theorem halts_re : REPred halts := query_partrec.dom_re

theorem fixedInput_notComputable : ¬ ComputablePred halts := by
  intro h
  obtain ⟨f,hf,hp⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c : Code => f (encode c),hf.comp Computable.encode,?_⟩
  funext c
  have h := congrFun hp (encode c)
  simpa only [halts,query,ofNat_encode] using h

/-- The target index always runs on input zero.  The input x is placed in the code,
not supplied to the target as a second parameter. -/
def specialize (c : Code) (x : Nat) : Nat := encode (Code.comp c (Code.const x))

theorem specialize_computable (c : Code) : Computable (specialize c) :=
  Computable.encode.comp ((Code.comp_prim.comp (Primrec.const c) Code.const_prim).to_comp)

theorem halts_specialize (c : Code) (x : Nat) : halts (specialize c x) ↔ (Code.eval c x).Dom := by
  unfold halts query specialize
  rw [ofNat_encode, Code.eval]
  simp [Part.bind_eq_bind]

def Reduces (p q : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, Computable f ∧ ∀ n, p n ↔ q (f n)

theorem fixedInput_manyOne {p : Nat → Prop} (hp : REPred p) : Reduces p halts := by
  let F : Nat →. Nat := fun n => Part.assert (p n) fun _ => Part.some 0
  have hF : Partrec F := by
    apply (hp.map (Computable.const (0 : Nat)).to₂).of_eq
    intro n
    apply Part.ext
    simp [F, Part.mem_assert_iff, Part.mem_map_iff,eq_comm]
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hF)
  refine ⟨specialize c,specialize_computable c,?_⟩
  intro n
  rw [halts_specialize,hc]
  rw [Part.dom_iff_mem]; simp [F,Part.mem_assert_iff]

theorem fixedInput_sigmaOneComplete :
    REPred halts ∧ ∀ p : Nat → Prop, REPred p → Reduces p halts :=
  ⟨halts_re,fun _ h => fixedInput_manyOne h⟩

theorem fixedInput_piOneComplete :
    REPred (fun n => ¬ ¬ halts n) ∧
    ∀ p : Nat → Prop, REPred (fun n => ¬p n) → Reduces p (fun n => ¬halts n) := by
  classical
  refine ⟨halts_re.of_eq (fun _ => not_not.symm),?_⟩
  intro p hp
  obtain ⟨f,hf,h⟩ := fixedInput_manyOne hp
  exact ⟨f,hf,fun n => not_not.symm.trans (not_congr (h n))⟩

#print axioms fixedInput_sigmaOneComplete
#print axioms fixedInput_piOneComplete
end A07Standard
