import StandardHalting
import Mathlib.Computability.TMToPartrec

namespace A07Standard
open Turing
open Turing.PartrecToTM2 (K' Γ' Λ' Cont' trNormal)

deriving instance Fintype for Turing.PartrecToTM2.K'

abbrev StackAlpha : K' → Type := fun _ => Γ'
abbrev TapeAlphabet := Turing.TM2to1.Γ' K' StackAlpha

example : Fintype TapeAlphabet := inferInstance

def inWord (n : Nat) : List TapeAlphabet :=
  Turing.TM2to1.trInit K'.main (Turing.PartrecToTM2.trList [n])

structure SupportedMachine where
  labels : Type
  labelInit : Inhabited labels
  machine : @Turing.TM0.Machine TapeAlphabet labels labelInit
  support : Finset labels
  closed : letI := labelInit; Turing.TM0.Supports machine ↑support

def SupportedMachine.halts (m : SupportedMachine) (w : List TapeAlphabet) : Prop :=
  letI := m.labelInit
  (Turing.TM0.eval m.machine w).Dom

theorem tm2_init_exact (c : Turing.ToPartrec.Code) (v : List Nat) :
    letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
    Turing.TM2.init (Γ := StackAlpha) (Λ := Λ') (σ := Option Γ') K'.main
      (Turing.PartrecToTM2.trList v) = Turing.PartrecToTM2.init c v := by
  change (⟨some (trNormal c Cont'.halt),none,
    Function.update (fun _ : K' => ([] : List Γ')) K'.main (Turing.PartrecToTM2.trList v)⟩ :
    Turing.PartrecToTM2.Cfg') = _
  unfold Turing.PartrecToTM2.init
  congr
  funext k
  cases k <;> simp [Turing.PartrecToTM2.K'.elim]

theorem tm2_domain_exact (c : Turing.ToPartrec.Code) (v : List Nat) :
    letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
    (Turing.TM2.eval Turing.PartrecToTM2.tr K'.main (Turing.PartrecToTM2.trList v)).Dom ↔
    (c.eval v).Dom := by
  letI : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  change (Turing.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
    (Turing.TM2.init K'.main (Turing.PartrecToTM2.trList v))).Dom ↔ _
  rw [tm2_init_exact c v,Turing.PartrecToTM2.tr_eval]
  rfl

theorem universal_supported_TM0 :
    ∃ m : SupportedMachine, ∀ n, m.halts (inWord n) ↔ A07Standard.halts n := by
  have hQ := (Nat.Partrec'.part_iff₁).mpr query_partrec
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
  intro n
  change (Turing.TM0.eval m0 (inWord n)).Dom ↔ _
  rw [Turing.TM1to0.tr_eval m1]
  unfold inWord
  rw [Turing.TM2to1.tr_eval_dom Turing.PartrecToTM2.tr,tm2_domain_exact c]
  have he := hc (⟨[n],rfl⟩ : List.Vector Nat 1)
  change c.eval [n] = pure <$> query n at he
  rw [he]
  rfl

#print axioms universal_supported_TM0
end A07Standard
