import FCRestriction

namespace FCRestriction
open Machines SerializedReductions FCGirth FCUniversalLift FCFixedOrdinary A07Standard
open Encodable FCComplete

def challenge (n : ℕ) : Trial := (decode (α:=Trial) n).getD ([],[],[])

theorem challenge_prim : Primrec challenge :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

def audit (r : ℕ) (c t : ℕ) :=
  ((PrimParse.flatPair c).map (fun p => pass r p (challenge t))).getD false

theorem audit_prim (r : ℕ) : Primrec₂ (audit r) := by
  have a : Primrec (fun t : (ℕ × ℕ) × Pair => pass r t.2 (challenge t.1.2)) :=
    (pass_prim r).comp Primrec.snd (challenge_prim.comp (Primrec.snd.comp Primrec.fst))
  exact (Primrec.option_getD.comp (Primrec.option_map
     (PrimParse.flatPair_prim.comp Primrec.fst) a.to₂) (Primrec.const false)).to₂

def eligible (r c : ℕ) := ∃ g, NatCodec.interpretGraph c = some g ∧ Structural r g

private theorem optSpec {X Y Z : Type} (u : Option X) (M : X → Y)
    (P : Y → Prop) (t : X → Z → Bool) (k : ℕ → Z) (hk : Function.Surjective k)
    (ht : ∀ x, (∀ z, t x z = true) ↔ P (M x)) :
    (∃ y, u.map M = some y ∧ P y) ↔
    (∀ n, (u.map (fun x => t x (k n))).getD false = true) := by
  cases u with
  | none => simp
  | some x =>
    change (∃ y, some (M x) = some y ∧ P y) ↔ ∀ n, t x (k n) = true
    constructor
    · rintro ⟨y,hy,hs⟩ n
      cases Option.some.inj hy
      exact (ht x).mpr hs _
    · refine fun h => ⟨_,rfl,(ht x).mp ?_⟩
      intro z; obtain ⟨n,rfl⟩ := hk z
      exact h n

theorem challenge_surj : Function.Surjective challenge := by
  intro z
  exact ⟨encode z,by simp [challenge]⟩

private theorem asGraph (n : ℕ) :
    NatCodec.interpretGraph n = (PrimParse.flatPair n).map graph := by
  rw [PrimClique.graph_parse]
  cases PrimParse.flatPair n with
  | none => rfl
  | some p => cases p; rfl

theorem audit_ok {r : ℕ} (hr : 2 ≤ r) (c : ℕ) :
    eligible r c ↔ ∀ n, audit r c n = true := by
  rw [eligible,asGraph c]
  exact optSpec (PrimParse.flatPair c) graph (Structural r) (pass r) challenge
    challenge_surj (spec hr)

def allFixed (r q c : ℕ) := eligible r c ∧ fixed q c

theorem restricted_pi {r q : ℕ} (hr : 2 ≤ r) (hq : 2 ≤ q) :
    PiOneComplete (allFixed r q) := by
  obtain ⟨f,g,hf,_,hp,_,hg,_,h⟩ := hard r q hr hq
  have hred : Reduces (fun e => ¬halts e) (allFixed r q) := by
    refine ⟨f,hf.to_comp,?_⟩
    intro e
    have hel : eligible r (f e) := ⟨_,hp e,hg e⟩
    exact (h e).trans ⟨fun z => ⟨hel,z⟩,fun z => z.2⟩
  refine ⟨?_,fun _ hp => (fixedInput_piOneComplete.2 _ hp).compose hred⟩
  cases q with
  | zero => omega
  | succ k =>
    let test := fun z : ℕ × ℕ => audit r z.1 z.2 && PrimFiniteColor.test (z.1,k,z.2)
    have pt : Primrec test :=
      Primrec.and.comp ((audit_prim r).comp Primrec.fst Primrec.snd)
        (PrimFiniteColor.test_prim.comp (Primrec.fst.pair ((Primrec.const k).pair Primrec.snd)))
    have eq (c : ℕ) : fixed (k+1) c ↔ ∀ t, PrimFiniteColor.test (c,k,t) = true := by
      simp only [fixed, PrimFiniteColor.test_correct,NatUpper.testFC]
      cases hn : NatCodec.interpretGraph c with
      | none => simp
      | some g =>
        simp only [Option.some.injEq, Proper,localColorValid_correct]
        constructor
        · rintro ⟨_,rfl,hx⟩
          exact (finite_color_compact boolTable _ _ _).mpr hx
        · intro hx
          exact ⟨_,rfl,(finite_color_compact boolTable _ _ _).mp hx⟩
    let ce : Certificate (fun c => ¬allFixed r (k+1) c) := {
      test := fun c n => !(test (c,n))
      testComputable := (Primrec.not.comp pt).to_comp.to₂
      characterize := by
        intro c
        have eq' : allFixed r (k+1) c ↔ ∀ t, test (c,t) = true := by
          simp only [allFixed,audit_ok hr,eq,test,Bool.and_eq_true,forall_and]
        rw [eq',not_forall]
        simp }
    exact ce.recursivelyEnumerable

def allFinite (r c : ℕ) := eligible r c ∧ NatCodec.natFC c

theorem restricted_sigma {r : ℕ} (hr : 2 ≤ r) :
    SigmaTwo (allFinite r) ∧ ∀ p, SigmaTwo p → Reduces p (allFinite r) := by
  constructor
  · let test := fun z : ℕ × ℕ × ℕ => audit r z.1 z.2.2 && PrimFiniteColor.test z
    have per : Primrec test :=
      Primrec.and.comp ((audit_prim r).comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        PrimFiniteColor.test_prim
    refine ⟨test,per.to_comp,?_⟩
    intro c
    simp only [allFinite,audit_ok hr,NatUpper.nat_fc_alternation,test,Bool.and_eq_true,
      PrimFiniteColor.test_correct]
    constructor
    · rintro ⟨a,k,b⟩
      exact ⟨k,fun n => ⟨a n,b n⟩⟩
    · rintro ⟨k,b⟩
      exact ⟨fun n => (b n).1,k,fun n => (b n).2⟩
  · obtain ⟨f,g,hf,_,hp,hg,h⟩ := FCComplete.reduction r hr
    intro p hp'
    refine (FCFIN.fin_hard hp').compose ⟨f,hf.to_comp,?_⟩
    intro e
    have hel : eligible r (f e) := ⟨_,hp e,structural (hg e)⟩
    exact (h e).trans ⟨fun z => ⟨hel,z⟩,fun z => z.2⟩

#print axioms restricted_sigma
#print axioms restricted_pi
end FCRestriction
