import Mathlib.Computability.Partrec
import NatCodec

namespace PrimCodec

theorem pack_formula (xs : List Bool) :
    NatCodec.pack xs = xs.foldr (fun x z => 2*z + NatCodec.bitVal x) 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [NatCodec.pack,ih]

theorem pack_prim : Primrec NatCodec.pack := by
  have h : Primrec (fun (x : Bool × Nat) => 2*x.2+NatCodec.bitVal x.1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      ((Primrec.dom_bool NatCodec.bitVal).comp Primrec.fst)
  exact (Primrec.list_foldr Primrec.id (Primrec.const 1) (h.comp Primrec.snd).to₂).of_eq
    (fun x => (pack_formula x).symm)

def deps (n : Nat) := if n ≤ 1 then [] else [n/2]

def bit (n : Nat) := decide (n%2=1)

def combine (n : Nat) (xs : List (Option (List Bool))) : Option (Option (List Bool)) :=
  if n≤1 then some (if n=1 then some [] else none)
  else xs.head?.map (fun x => x.map (fun r => bit n :: r))

theorem le_prim : PrimrecPred (fun n : Nat => n ≤ 1) :=
  Primrec.nat_le.comp Primrec.id (Primrec.const 1)

theorem eq_prim : PrimrecPred (fun n : Nat => n = 1) :=
  Primrec.eq.comp Primrec.id (Primrec.const 1)

theorem bit_prim : Primrec bit := by
  unfold bit
  exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)

theorem deps_prim : Primrec deps := by
  unfold deps
  apply Primrec.ite le_prim (Primrec.const [])
  exact Primrec.list_cons.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const [])

theorem combine_prim : Primrec₂ combine := by
  unfold Primrec₂ combine
  apply Primrec.ite (le_prim.comp Primrec.fst)
  · exact Primrec.option_some.comp (Primrec.ite (eq_prim.comp Primrec.fst)
      (Primrec.const (some [])) (Primrec.const none))
  · apply Primrec.option_map (Primrec.list_head?.comp Primrec.snd)
    have inner : Primrec (fun v : (Nat × List (Option (List Bool))) × Option (List Bool) =>
      v.2.map (fun r => bit v.1.1 :: r)) :=
      Primrec.option_map Primrec.snd
        ((Primrec.list_cons.comp (bit_prim.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd).to₂)
    exact inner.to₂

theorem unpack_prim : Primrec NatCodec.unpack := by
  apply Primrec.nat_omega_rec' NatCodec.unpack Primrec.id deps_prim combine_prim
  · intro b b' h
    by_cases hh : b ≤ 1
    · simp [deps,hh] at h
    · simp [deps,hh] at h
      subst b'
      change b/2 < b
      omega
  · intro b
    rw [NatCodec.unpack]
    by_cases h : b ≤ 1 <;> simp [combine,deps,bit,h]

theorem unpack_computable : Computable NatCodec.unpack := unpack_prim.to_comp

end PrimCodec
