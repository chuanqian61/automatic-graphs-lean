import StandardInputWord
import StandardTM0
import FCExact

/-! Uniform fixed-machine threshold test by finite, checkable evaluation certificates.
    A row has output, fuel, argument. The threshold is encoded by n one bits. -/
set_option maxHeartbeats 1100000
namespace FCStage
open Nat.Partrec (Code)
open Encodable Denumerable A07Standard
abbrev Row := ℕ × ℕ × ℕ

def outputs (e : ℕ) : Set ℕ := {x | ∃ s, x ∈ Code.eval (ofNat Code e) s}

def fresh (x : ℕ) (l : List Row) : Bool :=
  l.foldr (fun t ok => bif (t.1 == x) then false else ok) true

theorem fresh_prim : Primrec₂ fresh := by
  have hs : Primrec (fun p : (ℕ × List Row) × Row × Bool =>
      bif p.2.1.1 == p.1.1 then false else p.2.2) :=
    Primrec.cond (Primrec.beq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)) (Primrec.const false) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr Primrec.snd (Primrec.const true) hs.to₂).to₂

theorem fresh_exact (x : ℕ) (l : List Row) :
    fresh x l = true ↔ x ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [fresh]
  | cons a l ih =>
    change (bif a.1 == x then false else fresh x l) = true ↔ _
    by_cases h : a.1 = x
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr h]
      simp [ih,Ne.symm h]

def test (e : ℕ) (t : Row) : Bool :=
  decide (Code.evaln t.2.1 (ofNat Code e) t.2.2 = some t.1)

theorem test_prim : Primrec₂ test := by
  have he : Primrec (fun p : ℕ × Row => Code.evaln p.2.2.1 (ofNat Code p.1) p.2.2.2) :=
    Code.evaln_prim.comp (((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      ((Primrec.ofNat Code).comp Primrec.fst)).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.eq.comp he (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))).to₂

def cert (e : ℕ) (l : List Row) : Bool :=
  List.recOn l true (fun t tail ok =>
    bif test e t then bif fresh t.1 tail then ok else false else false)

theorem cert_prim : Primrec₂ cert := by
  have hs : Primrec (fun p : (ℕ × List Row) × Row × List Row × Bool =>
      bif test p.1.1 p.2.1 then
        bif fresh p.2.1.1 p.2.2.1 then p.2.2.2 else false else false) :=
    Primrec.cond (test_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.cond (fresh_prim.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const false)) (Primrec.const false)
  exact (Primrec.list_rec Primrec.snd (Primrec.const true) hs.to₂).to₂

theorem cert_exact (e : ℕ) (l : List Row) :
    cert e l = true ↔ (l.map Prod.fst).Nodup ∧ ∀ t ∈ l, test e t = true := by
  induction l with
  | nil => simp [cert]
  | cons a l ih =>
    change (bif test e a then bif fresh a.1 l then cert e l else false else false) = true ↔ _
    simp only [List.map_cons,List.nodup_cons,List.forall_mem_cons,← fresh_exact]
    cases test e a <;> cases fresh a.1 l <;> simp [ih]

theorem cert_iff (e n : ℕ) : (∃ l : List Row, l.length = n ∧ cert e l = true) ↔
    Nonempty (Fin n ↪ outputs e) := by
  constructor
  · rintro ⟨l,rfl,h⟩
    obtain ⟨hn,ht⟩ := (cert_exact e l).mp h
    have hm (i : Fin (l.map Prod.fst).length) : (l.map Prod.fst).get i ∈ outputs e := by
      obtain ⟨t,hmem,he⟩ := List.mem_map.mp (List.get_mem _ i)
      rw [←he]
      exact ⟨t.2.2, Code.evaln_sound (of_decide_eq_true (ht t hmem))⟩
    have hi := List.nodup_iff_injective_get.mp hn
    rw [show l.length = (l.map Prod.fst).length by simp]
    exact ⟨⟨fun i => ⟨_, hm i⟩,fun _ _ h => hi (congrArg Subtype.val h)⟩⟩
  · rintro ⟨f⟩
    have hs : ∀ i : Fin n, ∃ t : Row, t.1 = (f i).val ∧ test e t = true := by
      intro i
      obtain ⟨s,hs⟩ := (f i).property
      obtain ⟨k,hk⟩ := Code.evaln_complete.mp hs
      exact ⟨⟨_,k,s⟩,rfl,decide_eq_true hk⟩
    choose t ht he using hs
    refine ⟨List.ofFn t,List.length_ofFn,(cert_exact ..).mpr ⟨?_,?_⟩⟩
    · rw [List.map_ofFn,List.nodup_ofFn]
      intro i j h
      exact f.injective (Subtype.ext ((ht i).symm.trans (h.trans (ht j))))
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact he i
end FCStage
namespace FCStage
open Nat.Partrec (Code)
open Encodable Denumerable A07Standard

def unary (n : ℕ) : ℕ := Nat.rec 0 (fun _ r => r+r+1) n

theorem unary_prim : Primrec unary := by
  have hs : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2+p.2.2+1) :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  exact Primrec.nat_rec' Primrec.id (Primrec.const 0) hs.to₂

theorem unary_inj : Function.Injective unary := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b
    · rfl
    · rename_i b
      change 0 = unary b+unary b+1 at h
      omega
  | succ a ih =>
    intro b h
    cases b with
    | zero => change unary a+unary a+1 = 0 at h; omega
    | succ b =>
      change unary a+unary a+1 = unary b+unary b+1 at h
      exact congrArg Nat.succ (ih (by omega))

def stage (p : (ℕ × ℕ) × ℕ) : Bool :=
  let l := ofNat (List Row) p.2
  bif unary l.length == p.1.2 then cert p.1.1 l else false

theorem stage_prim : Primrec stage := by
  have hl : Primrec (fun p : (ℕ × ℕ) × ℕ => ofNat (List Row) p.2) :=
    (Primrec.ofNat _).comp Primrec.snd
  exact Primrec.cond (Primrec.beq.comp (unary_prim.comp (Primrec.list_length.comp hl))
    (Primrec.snd.comp Primrec.fst)) (cert_prim.comp (Primrec.fst.comp Primrec.fst) hl)
    (Primrec.const false)

def search (e u : ℕ) : Part ℕ := Nat.rfind (fun s => Part.some (stage ((e,u),s)))

theorem search_partrec : Partrec₂ search :=
  (Partrec.rfind (p := fun p s => Part.some (stage (p,s))) stage_prim.to_comp.partrec.to₂).to₂

theorem search_exact (e n : ℕ) :
    (search e (unary n)).Dom ↔ Nonempty (Fin n ↪ outputs e) := by
  rw [← cert_iff, search, Nat.rfind_dom]
  constructor
  · rintro ⟨s,hs,_⟩
    rw [Part.mem_some_iff] at hs
    let l := ofNat (List Row) s
    change true = (bif unary l.length == unary n then cert e l else false) at hs
    cases h : unary l.length == unary n with
    | false => simp [h] at hs
    | true => exact ⟨l,unary_inj (beq_iff_eq.mp h), by simpa [h] using hs.symm⟩
  · rintro ⟨l,hl,hc⟩
    refine ⟨encode l,?_,fun _ => trivial⟩
    simp [stage,hl,hc]
end FCStage
namespace FCStage
open A07Standard
open Turing
open Turing.PartrecToTM2 (K' Γ' Λ' Cont' trNormal trNat trNum trPosNum trList)

def input (e n : ℕ) : List TapeAlphabet :=
  Turing.TM2to1.trInit K'.main (trList [e,unary n])

theorem thresholdTM0 :
    ∃ m : SupportedMachine, ∀ e n, m.halts (input e n) ↔ Nonempty (Fin n ↪ outputs e) := by
  have hQ := Nat.Partrec'.part_iff₂.mpr search_partrec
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
  intro e n
  change (Turing.TM0.eval m0 (input e n)).Dom ↔ _
  rw [Turing.TM1to0.tr_eval m1]
  unfold input
  rw [Turing.TM2to1.tr_eval_dom Turing.PartrecToTM2.tr,tm2_domain_exact c]
  have he := hc (⟨[e,unary n],rfl⟩ : List.Vector Nat 2)
  change c.eval [e,unary n] = pure <$> search e (unary n) at he
  rw [he,← search_exact e n]
  rfl

theorem unary_bits (n : ℕ) : trNat (unary n) = List.replicate n Γ'.bit1 := by
  induction n with
  | zero => exact Turing.PartrecToTM2.trNat_zero
  | succ n ih =>
    change trNat (unary n + unary n + 1) = _
    generalize unary n = a at ih ⊢
    rw [List.replicate_succ,← ih]
    cases h : (a : Num) with
    | zero =>
      have ha : a = 0 := by simpa [Num.to_of_nat] using congrArg (fun z : Num => (z : ℕ)) h
      subst a
      change trNat (PosNum.one : ℕ) = Γ'.bit1 :: trNat 0
      rw [Turing.PartrecToTM2.trNat_zero,trNat,PosNum.of_to_nat]; rfl
    | pos p =>
      have ha : a = (p : ℕ) := by
        simpa [Num.to_of_nat,Num.cast_pos] using congrArg (fun z : Num => (z : ℕ)) h
      have hb : a+a+1 = (p.bit1 : ℕ) := by rw [PosNum.cast_bit1,ha]
      rw [hb]
      simp only [trNat,PosNum.of_to_nat,h,trNum,trPosNum]

end FCStage
#print axioms FCStage.stage_prim
#print axioms FCStage.thresholdTM0
#print axioms FCStage.unary_bits
namespace FCStage
open A07Standard
open Turing.PartrecToTM2
theorem input_shape (e n : ℕ) :
    input e n =
      decodeInputLetter 2 ::
        (List.replicate n (topBit Γ'.bit1) ++
          (topBit Γ'.cons :: ((trNat e).reverse.map topBit))) := by
  simp [input,Turing.TM2to1.trInit,trList,List.reverse_append,topBit,decodeInputLetter,unary_bits]
end FCStage
#print axioms FCStage.input_shape
