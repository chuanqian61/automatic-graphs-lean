import NatCodec

namespace NatUpper
open Machines SerializedReductions NatCodec

def testBCL (code n : Nat) : Bool :=
  match interpretGraph code with
  | none => false
  | some g => bclWitness boolTable (vertex g) (edge g) n

def testFC (code k n : Nat) : Bool :=
  match interpretGraph code with
  | none => false
  | some g => localColorValid boolTable (vertex g) (edge g) k n

def testRC (code n : Nat) : Bool :=
  match interpretGraph code with
  | none => false
  | some g => rcSearch boolTable (vertex g) (edge g) n

def testRS (code n : Nat) : Bool :=
  match interpret (prod image image) code with
  | none => false
  | some (a,b) => rsSearch boolTable (deserializeDFA binaryPairs a) (deserializeDFA binaryPairs b) n

theorem nat_bcl_search (code : Nat) :
    natBCL code ↔ ∃ n, testBCL code n = true := by
  unfold natBCL testBCL
  cases h : interpretGraph code with
  | none => simp
  | some g =>
    simp only [Option.some.injEq]
    rw [show (∃ p, g = p ∧ _) ↔ _ from ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨g,rfl,h⟩⟩]
    exact bcl_sigma_one ..

theorem nat_nonbcl_search (code : Nat) :
    ¬natBCL code ↔ ∀ n, testBCL code n = false := by
  rw [nat_bcl_search,not_exists]
  simp

theorem nat_fc_alternation (code : Nat) :
    natFC code ↔ ∃ k, ∀ n, testFC code k n = true := by
  unfold natFC testFC
  cases h : interpretGraph code with
  | none => simp
  | some g =>
    simp only [Option.some.injEq]
    rw [show (∃ p, g = p ∧ _) ↔ _ from ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨g,rfl,h⟩⟩]
    exact fc_upper ..

theorem nat_rc_search (code : Nat) :
    natRC code ↔ ∃ n, testRC code n = true := by
  unfold natRC testRC
  cases h : interpretGraph code with
  | none => simp
  | some g =>
    simp only [Option.some.injEq]
    rw [show (∃ p, g = p ∧ _) ↔ _ from ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨g,rfl,h⟩⟩]
    exact rc_upper ..

theorem nat_rs_search (code : Nat) :
    natRS code ↔ ∃ n, testRS code n = true := by
  unfold natRS testRS
  cases h : interpret (prod image image) code with
  | none => simp
  | some v =>
    obtain ⟨a,b⟩ := v
    constructor
    · rintro ⟨x,y,h,rs,hr⟩
      cases h
      exact (rsSearch_correct ..).mpr ⟨rs,hr⟩
    · intro h
      obtain ⟨rs,hr⟩ := (rsSearch_correct ..).mp h
      exact ⟨a,b,rfl,rs,hr⟩

end NatUpper
