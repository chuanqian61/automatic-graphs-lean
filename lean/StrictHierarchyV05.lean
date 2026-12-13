import ClassificationV05

namespace V05
open A07Standard NatCodec Denumerable
open Nat.Partrec (Code)

theorem re_pull {p q : Nat → Prop} (h : Reduces p q) (hq : REPred q) : REPred p := by
  obtain ⟨f,hf,eq⟩ := h
  have hh : REPred (fun n => q (f n)) := hq.comp hf
  exact hh.of_eq (fun n => (eq n).symm)

theorem notHalts_not_RE : ¬ REPred (fun n => ¬ halts n) :=
  fun h => fixedInput_notComputable (ComputablePred.computable_iff_re_compl_re'.2 ⟨halts_re,h⟩)

def noHit (p : Nat × Nat × Nat) : Bool :=
  !(Code.evaln p.2.2 (ofNat Code p.1) 0).isSome

theorem noHit_prim : Primrec noHit :=
  Primrec.not.comp <| Primrec.option_isSome.comp <| Code.evaln_prim.comp <|
    ((Primrec.snd.comp Primrec.snd).pair ((Primrec.ofNat Code).comp Primrec.fst)).pair
      (Primrec.const 0)

theorem notHalts_sigmaTwo : SigmaTwo (fun n => ¬ halts n) := by
  refine ⟨noHit,noHit_prim.to_comp,?_⟩
  intro n
  constructor
  · intro hn
    refine ⟨0,fun s => ?_⟩
    cases he : Code.evaln s (ofNat Code n) 0 with
    | none => simp [noHit,he]
    | some x =>
      exfalso
      apply hn
      exact Part.dom_iff_mem.mpr ⟨x, Code.evaln_complete.mpr ⟨s,by simp [he]⟩⟩
  · rintro ⟨k,hk⟩ h
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨s,hs⟩ := Code.evaln_complete.mp hx
    have hk' := hk s
    cases he : Code.evaln s (ofNat Code n) 0 <;> simp_all [noHit]

theorem FC_neither_RE_nor_coRE :
    ¬ REPred natFC ∧ ¬ REPred (fun n => ¬ natFC n) := by
  constructor
  · intro h
    exact notHalts_not_RE (re_pull ((by_FIN FCComplete.fin_reduces).2 _ notHalts_sigmaTwo) h)
  · intro h
    exact notHalts_not_RE (re_pull StandardBC73.toFC.complement h)

#print axioms FC_neither_RE_nor_coRE
end V05
