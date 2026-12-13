import FCFIN
import FCStage
import FCCompiledSwitch

namespace FCStage
open A07Standard
open Turing.PartrecToTM2

theorem finite_iff (e : ℕ) : (outputs e).Finite ↔ FCFIN.FIN e := by
  constructor
  · intro h
    refine ⟨h.toFinset.sup id,?_⟩
    intro x hx
    exact Finset.le_sup (f := id) (b := x) (s := h.toFinset) (by simpa using (show x ∈ outputs e from hx))
  · rintro ⟨K,hK⟩
    let f : outputs e → Fin (K+1) := fun x => ⟨x.val,Nat.lt_succ_of_le (hK x.val x.property)⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective f (fun _ _ h => Subtype.ext
      (congrArg Fin.val h)))

def decode (t : ℕ) : TapeAlphabet :=
  if t = 3 then topBit Γ'.cons else decodeInputLetter t

def raw (e n : ℕ) : List ℕ := 2 :: (List.replicate n 1 ++ 3 :: (numericInput e).tail)

theorem suffix_decode (e : ℕ) : (numericInput e).tail.map decode = (trNat e).reverse.map topBit := by
  have same : (numericInput e).tail.map decode = (numericInput e).tail.map decodeInputLetter := by
    apply List.map_congr_left
    intro a ha
    have hl := numericInput_tags e a (List.mem_of_mem_tail ha)
    exact if_neg (by omega)
  rw [same,List.map_tail,numericInput_decode]
  simp [inWord,Turing.TM2to1.trInit,trList,List.reverse_append,topBit]

theorem raw_decode (e n : ℕ) : (raw e n).map decode = input e n := by
  rw [input_shape]
  simp only [raw,List.map_cons,List.map_append,List.map_replicate,suffix_decode]
  rfl

theorem raw_small (e n : ℕ) : ∀ t ∈ raw e n, t < 4 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|h
  · decide
  rcases List.mem_append.mp h with h|h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    decide
  rcases List.mem_cons.mp h with rfl|h
  · decide
  · exact Nat.lt_succ_of_lt (numericInput_tags e _ (List.mem_of_mem_tail h))

theorem raw_prim : Primrec₂ raw := by
  have hr : Primrec (fun p : ℕ × ℕ => List.replicate p.2 (1:ℕ)) := by
    have hs : Primrec (fun p : (ℕ × ℕ) × ℕ × List ℕ => 1 :: p.2.2) :=
      Primrec.list_cons.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)
    apply (Primrec.nat_rec' Primrec.snd (Primrec.const []) hs.to₂).of_eq
    intro p
    induction p.2 with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ]
      exact congrArg (List.cons 1) ih
  exact (Primrec.list_cons.comp (Primrec.const 2) (Primrec.list_append.comp hr
    (Primrec.list_cons.comp (Primrec.const 3) (Primrec.list_tail.comp
      (numericInput_prim.comp Primrec.fst))))).to₂

theorem raw_machine :
    ∃ m : SupportedMachine, ∀ e n, m.halts ((raw e n).map decode) ↔ Nonempty (Fin n ↪ outputs e) := by
  obtain ⟨m,h⟩ := thresholdTM0
  exact ⟨m,fun e n => by rw [raw_decode,h]⟩

/-- Remaining bridge is *explicit*: prove that some finite-width switch hits iff
the fixed threshold machine halts on the parsed input. No such bridge is assumed globally. -/
theorem via_finite_width :
    ∃ m : SupportedMachine, ∀ (e : ℕ) (L : FCSwitch.Library),
      (∀ n, 0 < n ∧ m.halts ((raw e n).map decode) ↔
       ∃ i, L.n i = n ∧ FCSwitch.Hits (L.switch i) (L.switch i).start) →
      FCSwitch.Seed L →
      ((∃ q, Nonempty (AutoGraphs.Coloring (FCSwitch.Full L) q)) ↔ FCFIN.FIN e) := by
  obtain ⟨m,hm⟩ := raw_machine
  refine ⟨m,?_⟩
  intro e L hb hs
  have ht : FCSwitch.Threshold L (outputs e) := by
    intro n
    rw [← hb, hm]
    rfl
  exact (FCSwitch.finIff L (outputs e) ht hs).trans (finite_iff e)

end FCStage
#print axioms FCStage.raw_prim
#print axioms FCStage.raw_machine
#print axioms FCStage.via_finite_width
