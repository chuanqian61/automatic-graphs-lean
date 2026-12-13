import FCStage
import StandardSource
import DirectInput
import RevTime

/-! One universal program for all single-factor keys. The physical width
of the unpadded start is e=b+4. Its first column is the TM0 header, the
remaining b+3 columns are identical one-bit tape cells. -/
namespace FixedSource
open A07Standard
open Nat.Partrec (Code)
open Encodable Denumerable
set_option maxHeartbeats 1200000

def valid (u : ℕ) (j : ℕ) : Bool :=
  let p := ofNat (ℕ × ℕ × ℕ) j
  bif FCStage.unary (p.1+3) == u then FCStage.test p.1 (p.2.1,p.2.2,0) else false

theorem valid_prim : Primrec₂ valid := by
  have hp : Primrec (fun p : ℕ × ℕ => ofNat (ℕ × ℕ × ℕ) p.2) :=
    (Primrec.ofNat _).comp Primrec.snd
  have ha := Primrec.fst.comp hp
  have hb := Primrec.snd.comp hp
  exact (Primrec.cond (Primrec.beq.comp (FCStage.unary_prim.comp
    (Primrec.nat_add.comp ha (Primrec.const 3))) Primrec.fst)
    (FCStage.test_prim.comp ha ((Primrec.fst.comp hb).pair
      ((Primrec.snd.comp hb).pair (Primrec.const 0)))) (Primrec.const false)).to₂

def runQuery (u : ℕ) : Part ℕ := Nat.rfind (fun j => Part.some (valid u j))

theorem runQuery_partrec : Partrec runQuery :=
  Partrec.rfind (p := fun u j => Part.some (valid u j)) valid_prim.to_comp.partrec

theorem runQuery_exact (b : ℕ) :
    (runQuery (FCStage.unary (b+3))).Dom ↔ A07Standard.halts b := by
  rw [runQuery,Nat.rfind_dom,A07Standard.halts,query,Part.dom_iff_mem]
  constructor
  · rintro ⟨j,hj,_⟩
    rw [Part.mem_some_iff] at hj
    let p := ofNat (ℕ × ℕ × ℕ) j
    change true = (bif FCStage.unary (p.1+3) == FCStage.unary (b+3)
      then FCStage.test p.1 (p.2.1,p.2.2,0) else false) at hj
    cases h : FCStage.unary (p.1+3) == FCStage.unary (b+3) with
    | false => simp [h] at hj
    | true =>
      have he : p.1 = b := Nat.add_right_cancel (FCStage.unary_inj (beq_iff_eq.mp h))
      subst b
      have hh : FCStage.test p.1 (p.2.1,p.2.2,0) = true := by simpa [h] using hj.symm
      exact ⟨_,Code.evaln_sound (of_decide_eq_true hh)⟩
  · rintro ⟨a,ha⟩
    obtain ⟨t,ht⟩ := Code.evaln_complete.mp ha
    exact ⟨encode (b,a,t),by simp [valid,FCStage.test]; exact ht,fun _ => trivial⟩

open Turing
open Turing.PartrecToTM2 (K' Γ' Λ' Cont' trNormal trNat trList)

def key (b : ℕ) := inWord (FCStage.unary (b+3))

theorem fixed_TM0 : ∃ m : SupportedMachine, ∀ b, m.halts (key b) ↔ A07Standard.halts b := by
  have hQ := (Nat.Partrec'.part_iff₁).mpr runQuery_partrec
  obtain ⟨c,hc⟩ := Turing.ToPartrec.Code.exists_code hQ
  letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  let m1 := Turing.TM2to1.tr Turing.PartrecToTM2.tr
  let m0 := Turing.TM1to0.tr m1
  have supp2 := Turing.PartrecToTM2.tr_supports c Cont'.halt
  have supp1 := Turing.TM2to1.tr_supports Turing.PartrecToTM2.tr supp2
  let s1 := Turing.TM2to1.trSupp Turing.PartrecToTM2.tr
    (Turing.PartrecToTM2.codeSupp c Cont'.halt)
  let s0 := Turing.TM1to0.trStmts m1 s1
  have supp0 : Turing.TM0.Supports m0 ↑s0 := Turing.TM1to0.tr_supports m1 supp1
  refine ⟨⟨_,inferInstance,m0,s0,supp0⟩,?_⟩
  intro b
  let n := FCStage.unary (b+3)
  rw [←runQuery_exact b]
  change (Turing.TM0.eval m0 (inWord n)).Dom ↔ _
  rw [Turing.TM1to0.tr_eval m1]
  unfold inWord
  rw [Turing.TM2to1.tr_eval_dom Turing.PartrecToTM2.tr,tm2_domain_exact c]
  have he := hc (⟨[n],rfl⟩ : List.Vector Nat 1)
  change c.eval [n] = pure <$> runQuery n at he
  rw [he]
  rfl

private theorem asSource_supported {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (m : Turing.TM0.Machine Γ Λ) {S : Set Λ} (h : Turing.TM0.Supports m S) :
    FoldedTape.ClosedSupport (asSource m) S := by
  refine ⟨h.1,?_⟩
  intro q g p a d hq he
  cases hx : m q g with
  | none => simp [asSource,RelativeTapeBridge.source,relMachine,hx] at he
  | some z =>
    obtain ⟨p',cmd⟩ := z
    have hEq : p'=p := by
      cases cmd with
      | write b =>
        simp [asSource,RelativeTapeBridge.source,relMachine,hx,command] at he
        exact he.1
      | move c =>
        cases c <;> simp [asSource,RelativeTapeBridge.source,relMachine,hx,command] at he <;> exact he.1
    subst p'
    exact h.2 hx hq

theorem finite_source : ∃ (Q : Type) (_ : Fintype Q)
    (m : FoldedTape.Source Q TapeAlphabet), ∀ n,
    (∃ k, Frames.run (FoldedTape.idealStep m) (FoldedTape.inputStart m (key n)) k = none)
    ↔ A07Standard.halts n := by
  classical
  obtain ⟨U,hU⟩ := fixed_TM0
  letI := U.labelInit
  let Q := {q : U.labels // q ∈ U.support}
  let m := FoldedTape.restrictSource (asSource U.machine) (asSource_supported U.machine U.closed)
  refine ⟨Q,inferInstance,m,?_⟩
  intro n
  rw [FoldedTape.restrict_halts_iff]
  exact (source_halts_iff ..).trans (hU n)

theorem key_shape (b : ℕ) :
    key b = decodeInputLetter 2 :: List.replicate (b+3) (topBit Γ'.bit1) := by
  simp [key,inWord,Turing.TM2to1.trInit,trList,List.reverse_append,topBit,decodeInputLetter,FCStage.unary_bits]

variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)
abbrev Start (Q : Type) := Tape.Config (FoldedTape.State Q) (FoldedTape.Cell TapeAlphabet)
def seed (b : ℕ) : Start Q := FoldedTape.directInput S (key b)
abbrev Ink (Q : Type) := FoldedTape.Cell TapeAlphabet ⊕
  (FoldedTape.State Q × FoldedTape.Cell TapeAlphabet)
def hd : Ink Q := .inr (.inr (S.start,false),⟨decodeInputLetter 2,S.blank,true⟩)
def one : Ink Q := .inl ⟨topBit Γ'.bit1,S.blank,false⟩

theorem word_shape (b : ℕ) :
    Tape.encode (seed S b) = hd S :: List.replicate (b+3) (one S) := by
  simp [seed,key_shape,Tape.encode,FoldedTape.directInput,hd,one,List.map_replicate]

theorem width (b : ℕ) : Tape.width (seed S b) = b+4 := by
  rw [← Tape.len, word_shape]; simp

theorem injective : Function.Injective (seed S) := by
  intro a b h
  have hh := congrArg Tape.width h
  simpa [width] using hh

theorem calibrated : ∃ (Q : Type) (_ : Fintype Q) (S : FoldedTape.Source Q TapeAlphabet),
    ∀ b, (∃ k, Frames.run (Tape.next (FoldedTape.folded S)) (seed S b) k = none) ↔ A07Standard.halts b := by
  obtain ⟨T,hT,m,hm⟩ := finite_source
  exact ⟨T,hT,m,fun b => (FoldedTape.direct_halting_iff m (key b)).trans (hm b)⟩
#print axioms calibrated
#print axioms width
end FixedSource
