import SymmetricChains

namespace Machines
variable {A : Type}

private def runs (d : DFA A) (u : List A) : Bool := d.out (u.foldl d.step d.init)

@[simp] private theorem universal_acc (u : List A) : acc (universal A) u := rfl

@[simp] private theorem empty_nacc (u : List A) : ¬ acc (emptyDFA A) u :=
  fun h => (complement_ok _ _).mp h (universal_acc u)

def codeWord (tests : List (DFA A)) (u : List A) : Bits :=
  tests.map (fun d => runs d u)

def codeDFA : List (DFA A) → Bits → DFA A
  | [],[] => universal A
  | d::ds,b::bs => conj (if b then d else complement d) (codeDFA ds bs)
  | _,_ => emptyDFA A

theorem codeDFA_correct (tests : List (DFA A)) (b : Bits) (u : List A) :
    acc (codeDFA tests b) u ↔ codeWord tests u = b := by
  induction tests generalizing b with
  | nil => cases b <;> simp [codeDFA,codeWord]
  | cons d ds ih =>
    cases b with
    | nil =>
      change acc (emptyDFA A) u ↔ runs d u :: codeWord ds u = []
      simp
    | cons b bs =>
      cases b
      · change acc (conj (complement d) (codeDFA ds bs)) u ↔ runs d u :: codeWord ds u = false :: bs
        rw [both,complement_ok,ih,List.cons.injEq]
        simp [runs,acc]
      · change acc (conj d (codeDFA ds bs)) u ↔ runs d u :: codeWord ds u = true :: bs
        rw [both,ih,List.cons.injEq]
        rfl

def chainDFA (tests : List (DFA A)) (c : Chain) : DFA A :=
  disjAll (c.map (codeDFA tests))

theorem chainDFA_correct (tests : List (DFA A)) (c : Chain) (u : List A) :
    acc (chainDFA tests c) u ↔ codeWord tests u ∈ c := by
  rw [chainDFA,disjAll_ok]
  constructor
  · rintro ⟨d,hm,ha⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    exact (codeDFA_correct _ _ _).mp ha ▸ (show _ ∈ c from hw)
  · intro h
    exact ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,(codeDFA_correct _ _ _).mpr rfl⟩

private theorem code_included_implies (tests : List (DFA A)) (u w : List A)
    (h : included (codeWord tests u) (codeWord tests w)) (d : DFA A) (hd : d ∈ tests)
    (hu : acc d u) : acc d w := by
  induction tests with
  | nil => simp at hd
  | cons p ps ih =>
    have hc : (runs p u = true → runs p w = true) ∧ included (codeWord ps u) (codeWord ps w) := h
    rcases List.mem_cons.mp hd with rfl|hd
    · exact hc.1 hu
    · exact ih hc.2 hd

def sepPred (p n : List A → List A → Prop) (rs : List (DFA A × DFA A)) : Prop :=
  (∀ u w, p u w → ∃ pq ∈ rs, acc pq.1 u ∧ acc pq.2 w) ∧
  (∀ u w, n u w → ¬ ∃ pq ∈ rs, acc pq.1 u ∧ acc pq.2 w)

def domainRel (v : DFA A) (e : List A → List A → Prop) (u w : List A) : Prop :=
  acc v u ∧ acc v w ∧ e u w

def coverPred (v : DFA A) (e : List A → List A → Prop) (classes : List (DFA A)) : Prop :=
  (∀ u, acc v u → ∃ d ∈ classes, acc d u) ∧
  (∀ d ∈ classes, ∀ u w, acc v u → acc v w → acc d u → acc d w → ¬e u w)

private theorem exact_forward (v : DFA A) (e : List A → List A → Prop) (m : Nat)
    (sym : ∀ u w, acc v u → acc v w → e u w → e w u)
    (rs : List (DFA A × DFA A)) (hr : rs.length ≤ m)
    (hs : sepPred (domainRel v e) (domainRel v Eq) rs) :
    ∃ ds : List (DFA A), ds.length ≤ binom m (m/2) ∧ coverPred v e ds := by
  let tests := rs.map Prod.fst ++ List.replicate (m-rs.length) (universal A)
  have ht : tests.length = m := by simp [tests]; omega
  have directed {u w : List A} (hu : acc v u) (hw : acc v w) (he : e u w) :
      ¬ included (codeWord tests u) (codeWord tests w) := by
    intro hi
    obtain ⟨pq,hp,hpu,hqw⟩ := hs.1 u w ⟨hu,hw,he⟩
    have hm : pq.1 ∈ tests := List.mem_append_left _ (List.mem_map.mpr ⟨pq,hp,rfl⟩)
    exact hs.2 w w ⟨hw,hw,rfl⟩
      ⟨pq,hp,code_included_implies _ _ _ hi _ hm hpu,hqw⟩
  refine ⟨(symChains m).map (chainDFA tests),by simp [symmetric_chain_count],?_,?_⟩
  · intro u _
    have hM : codeWord tests u ∈ bitWords m := (mem_bitWords _ _).mpr (by simp [codeWord,ht])
    have hF := ((symChains_perm m).mem_iff).mpr hM
    obtain ⟨c,hc,hu⟩ := List.mem_flatten.mp hF
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(chainDFA_correct _ _ _).mpr hu⟩
  · intro d hd u w hu hw cu cw he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    have hc' := (symChains_ok _ _ hc).2.2.1
    have hcu := (chainDFA_correct _ _ _).mp cu
    have hcw := (chainDFA_correct _ _ _).mp cw
    rcases included_total_on_chain c hc' _ _ hcu hcw with hi|hi
    · exact directed hu hw he hi
    · exact directed hw hu (sym u w hu hw he) hi

theorem bitWords_nodup (n : Nat) : (bitWords n).Nodup := by
  induction n with
  | zero => simp [bitWords]
  | succ n ih =>
    unfold bitWords List.Nodup
    apply List.pairwise_append.mpr
    refine ⟨ih.map _ (fun a b h e => h (List.cons.inj e).2),
      ih.map _ (fun a b h e => h (List.cons.inj e).2),?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simp

private theorem rank_inc (u w : Bits) (h : included u w) :
    wt u ≤ wt w ∧ (wt u=wt w → u=w) := by
  induction u generalizing w with
  | nil => cases w <;> simp [included,wt] at *
  | cons x xs ih =>
    cases w with
    | nil => exact False.elim h
    | cons y ys =>
      have htail := ih ys h.2
      have hb : x.toNat ≤ y.toNat := by cases x <;> cases y <;> simp_all [included]
      have hn : wt (x::xs) ≤ wt (y::ys) := by simp [wt]; omega
      refine ⟨hn,?_⟩
      intro he
      have ht : wt xs = wt ys := by simp [wt] at he; omega
      have hh : x.toNat = y.toNat := by simp [wt] at he; omega
      have hxy : x=y := by cases x <;> cases y <;> simp_all
      exact by rw [hxy,htail.2 ht]

private theorem nonincluded_witness (x y : Bits) (hl : x.length=y.length) (hn : ¬ included x y) :
    ∃ i < x.length, x.getD i false = true ∧ y.getD i false = false := by
  induction x generalizing y with
  | nil =>
    have he : y=[] := List.length_eq_zero_iff.mp hl.symm
    subst y
    exact False.elim (hn trivial)
  | cons b bs ih =>
    cases y with
    | nil => simp at hl
    | cons c cs =>
      by_cases hbc : b=true ∧ c=false
      · exact ⟨0,by simp,by simp [hbc.1],by simp [hbc.2]⟩
      · have htail : ¬ included bs cs := by
          intro he
          apply hn
          refine ⟨?_,he⟩
          intro ht
          cases c with
          | false => exact False.elim (hbc ⟨ht,rfl⟩)
          | true => rfl
        obtain ⟨i,hi,h1,h2⟩ := ih cs (by simpa using hl) htail
        exact ⟨i+1,by simp; omega,by simpa using h1,by simpa using h2⟩

private def firstCode (l : List (DFA A × Bits)) (u : List A) : Option Bits :=
  match l with
  | [] => none
  | (d,b)::l => if runs d u then some b else firstCode l u

private theorem code_first_witness (l : List (DFA A × Bits)) (u : List A) (b : Bits)
    (h : firstCode l u = some b) :
    ∃ d, (d,b) ∈ l ∧ acc d u := by
  induction l with
  | nil => simp [firstCode] at h
  | cons p ps ih =>
    rcases p with ⟨d,c⟩
    by_cases hr : acc d u
    · have h' : c=b := by
        have e : runs d u = true := hr
        simpa [firstCode,e] using h
      subst c
      exact ⟨d,List.mem_cons_self,hr⟩
    · have h' : firstCode ps u = some b := by
        have e : ¬runs d u = true := hr
        simpa [firstCode,e] using h
      obtain ⟨d',hm,ha⟩ := ih h'
      exact ⟨d',List.mem_cons_of_mem _ hm,ha⟩

private theorem firstCode_exists (l : List (DFA A × Bits)) (u : List A)
    (h : ∃ p ∈ l, acc p.1 u) : ∃ b, firstCode l u = some b := by
  induction l with
  | nil => simp at h
  | cons p ps ih =>
    rcases p with ⟨d,c⟩
    by_cases hr : acc d u
    · have e : runs d u = true := hr
      exact ⟨c,by simp [firstCode,e]⟩
    · obtain ⟨p,hp,ha⟩ := h
      have hp' := (List.mem_cons.mp hp).resolve_left (fun ee => by subst p; exact hr ha)
      obtain ⟨b,hb⟩ := ih ⟨p,hp',ha⟩
      have e : ¬runs d u = true := hr
      exact ⟨b,by simpa [firstCode,e] using hb⟩

def bitDFA (i : Nat) (l : List (DFA A × Bits)) : DFA A :=
  match l with
  | [] => emptyDFA A
  | (d,b)::l =>
    disj (conj d (if b.getD i false then universal A else emptyDFA A))
      (conj (complement d) (bitDFA i l))

private theorem bitDFA_first (i : Nat) (l : List (DFA A × Bits)) (u : List A) :
    acc (bitDFA i l) u ↔ ((firstCode l u).getD []).getD i false = true := by
  induction l with
  | nil => simp [bitDFA,firstCode,List.getD_eq_getElem?_getD]
  | cons p ps ih =>
    rcases p with ⟨d,b⟩
    by_cases hr : acc d u
    · have hd : runs d u = true := hr
      cases hb : b.getD i false <;>
        simp_all [bitDFA,disj_ok,both,complement_ok,firstCode,List.getD_eq_getElem?_getD]
    · have hd : ¬runs d u = true := hr
      simp [bitDFA,disj_ok,both,complement_ok,hr,ih,firstCode,hd]

private theorem same_bitword {l : List (DFA A × Bits)} (h : (l.map Prod.snd).Nodup)
    (d e : DFA A) (b : Bits) (hd : (d,b) ∈ l) (he : (e,b) ∈ l) : d=e := by
  induction l with
  | nil => simp at hd
  | cons x xs ih =>
    obtain ⟨hn,hc⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hd with hda|hd
    · rcases List.mem_cons.mp he with hea|he
      · exact congrArg Prod.fst (hda.trans hea.symm)
      · exact False.elim (hn ((congrArg Prod.snd hda) ▸ List.mem_map.mpr ⟨(e,b),he,rfl⟩))
    · rcases List.mem_cons.mp he with hea|he
      · exact False.elim (hn ((congrArg Prod.snd hea) ▸ List.mem_map.mpr ⟨(d,b),hd,rfl⟩))
      · exact ih hc hd he

private theorem zip_left_full (ds : List (DFA A)) (bs : List Bits) (h : ds.length ≤ bs.length) :
    (ds.zip bs).map Prod.fst = ds := by
  induction ds generalizing bs with
  | nil => rfl
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons b bs => simp [ih bs (by simpa using h)]

private theorem zip_right_prefix (ds : List (DFA A)) (bs : List Bits) :
    (ds.zip bs).map Prod.snd = bs.take ds.length := by
  induction ds generalizing bs with
  | nil => simp
  | cons d ds ih =>
    cases bs <;> simp [ih]

private theorem exact_backward (v : DFA A) (e : List A → List A → Prop) (m : Nat)
    (ds : List (DFA A)) (hd : ds.length ≤ binom m (m/2)) (h : coverPred v e ds) :
    ∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      sepPred (domainRel v e) Eq rs := by
  let bs := (bitWords m).filter (fun x => decide (wt x=m/2))
  have hbs : bs.length = binom m (m/2) := count_rank m _
  let z := ds.zip bs
  have hleft : z.map Prod.fst = ds := zip_left_full ds bs (hbs.symm ▸ hd)
  have hright : z.map Prod.snd = bs.take ds.length := zip_right_prefix ds bs
  have hz : (z.map Prod.snd).Nodup := by
    rw [hright]
    exact (List.Pairwise.take (List.Pairwise.filter _ (bitWords_nodup m)))
  let rs := (List.range m).map (fun i => (bitDFA i z,complement (bitDFA i z)))
  refine ⟨rs,by simp [rs],?_,?_⟩
  · intro u w he
    obtain ⟨hu,hw,he⟩ := he
    have hx (x : List A) (hx : acc v x) : ∃ b, firstCode z x = some b := by
      obtain ⟨d,hd,ha⟩ := h.1 x hx
      have hmem : d ∈ z.map Prod.fst := hleft.symm ▸ hd
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
      exact firstCode_exists z x ⟨p,hp,ha⟩
    obtain ⟨x,hx⟩ := hx u hu
    obtain ⟨y,hy⟩ := ‹∀ x : List A, acc v x → ∃ b, firstCode z x = some b› w hw
    obtain ⟨p,hp,hpu⟩ := code_first_witness z u x hx
    obtain ⟨q,hq,hqw⟩ := code_first_witness z w y hy
    have hpx : p ∈ ds := hleft ▸ List.mem_map.mpr ⟨(p,x),hp,rfl⟩
    have hxy : x ≠ y := by
      intro ee
      subst y
      have hb := same_bitword hz p q x hp hq
      subst q
      exact h.2 p hpx u w hu hw hpu hqw he
    have hW (d : DFA A) (b : Bits) (hmem : (d,b) ∈ z) : b.length=m ∧ wt b=m/2 := by
      have hm : b ∈ z.map Prod.snd := List.mem_map.mpr ⟨(d,b),hmem,rfl⟩
      rw [hright] at hm
      have hh := List.mem_filter.mp ((List.take_sublist _ _).subset hm)
      exact ⟨(mem_bitWords _ _).mp hh.1,of_decide_eq_true hh.2⟩
    obtain ⟨xl,xw⟩ := hW p x hp
    obtain ⟨yl,yw⟩ := hW q y hq
    have hni : ¬ included x y := fun h => hxy ((rank_inc _ _ h).2 (xw.trans yw.symm))
    obtain ⟨i,hi,h1,h2⟩ := nonincluded_witness x y (xl.trans yl.symm) hni
    refine ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,?_,?_⟩
    · exact (bitDFA_first _ _ _).mpr (by simpa [hx] using h1)
    · apply (complement_ok _ _).mpr
      intro h
      have hh := (bitDFA_first _ _ _).mp h
      have hh' : y.getD i false = true := by simpa only [hy,Option.getD_some] using hh
      rw [h2] at hh'
      exact Bool.noConfusion hh' 
  · intro u w he hm
    subst w
    obtain ⟨pq,hpq,ha,hb⟩ := hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hpq
    exact (complement_ok _ _).mp hb ha

/-- Exact rectangle budget, even for a nonautomatic or noncomputable edge predicate. -/
theorem edge_diag_exact_pred (v : DFA A) (e : List A → List A → Prop) (m : Nat)
    (sym : ∀ u w, acc v u → acc v w → e u w → e w u) :
    (∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      sepPred (domainRel v e) Eq rs) ↔
    ∃ ds : List (DFA A), ds.length ≤ binom m (m/2) ∧ coverPred v e ds := by
  constructor
  · rintro ⟨rs,hr,hs⟩
    exact exact_forward v e m sym rs hr ⟨hs.1,fun u w h => hs.2 u w h.2.2⟩
  · rintro ⟨ds,hd,h⟩
    exact exact_backward v e m ds hd h

theorem edge_diag_restricted_exact_pred (v : DFA A) (e : List A → List A → Prop) (m : Nat)
    (sym : ∀ u w, acc v u → acc v w → e u w → e w u) :
    (∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      sepPred (domainRel v e) (domainRel v Eq) rs) ↔
    ∃ ds : List (DFA A), ds.length ≤ binom m (m/2) ∧ coverPred v e ds := by
  constructor
  · rintro ⟨rs,hr,hs⟩
    exact exact_forward v e m sym rs hr hs
  · rintro ⟨ds,hd,h⟩
    obtain ⟨rs,hr,hs⟩ := exact_backward v e m ds hd h
    exact ⟨rs,hr,hs.1,fun u w h => hs.2 u w h.2.2⟩

theorem edge_diag_exact (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (m : Nat)
    (sym : ∀ u w, acc v u → acc v w → acc e (zipPad u w) → acc e (zipPad w u)) :
    (∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      recognizedSep (within v e) (eqDFA a) rs) ↔
    ∃ ds : List (DFA A), ds.length ≤ binom m (m/2) ∧ colorCover v e ds := by
  simpa only [sepPred, recognizedSep, domainRel, within_zip, eqDFA_zip, coverPred, colorCover]
    using edge_diag_exact_pred v (fun u w => acc e (zipPad u w)) m sym

theorem edge_diag_restricted_exact (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (m : Nat)
    (sym : ∀ u w, acc v u → acc v w → acc e (zipPad u w) → acc e (zipPad w u)) :
    (∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      recognizedSep (within v e) (within v (eqDFA a)) rs) ↔
    ∃ ds : List (DFA A), ds.length ≤ binom m (m/2) ∧ colorCover v e ds := by
  simpa only [sepPred, recognizedSep, domainRel, within_zip, eqDFA_zip, coverPred, colorCover]
    using edge_diag_restricted_exact_pred v (fun u w => acc e (zipPad u w)) m sym

/-- Comparison by regular rectangles for an arbitrary edge predicate. -/
theorem diag_budget_pred (v : DFA A) (e : List A → List A → Prop) (m : Nat) :
    (∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      sepPred (domainRel v Eq) (domainRel v e) rs) ↔
    ∃ ds : List (DFA A), ds.length ≤ m ∧ coverPred v e ds := by
  constructor
  · rintro ⟨rs,hr,hs⟩
    refine ⟨rs.map (fun pq => conj pq.1 pq.2),by simpa using hr,?_,?_⟩
    · intro u hu
      obtain ⟨pq,hp,hl,hr⟩ := hs.1 u u ⟨hu,hu,rfl⟩
      exact ⟨_,List.mem_map.mpr ⟨pq,hp,rfl⟩,(both _ _ _).mpr ⟨hl,hr⟩⟩
    · intro d hd u w hu hw hdu hdw he
      obtain ⟨pq,hp,rfl⟩ := List.mem_map.mp hd
      exact hs.2 u w ⟨hu,hw,he⟩
        ⟨pq,hp,((both _ _ _).mp hdu).1,((both _ _ _).mp hdw).2⟩
  · rintro ⟨ds,hd,h⟩
    refine ⟨ds.map (fun d => (d,d)),by simpa using hd,?_,?_⟩
    · intro u w he
      obtain ⟨hu,_,rfl⟩ := he
      obtain ⟨d,hd,ha⟩ := h.1 u hu
      exact ⟨(d,d),List.mem_map.mpr ⟨d,hd,rfl⟩,ha,ha⟩
    · intro u w he hn
      obtain ⟨pq,hp,ha,hb⟩ := hn
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
      exact h.2 d hd u w he.1 he.2.1 ha hb he.2.2

/-- Equality on the full word domain costs no extra rectangle when V is nonempty. -/
theorem full_diag_budget_pred (v : DFA A) (e : List A → List A → Prop) (m : Nat)
    (hne : ∃ w, acc v w) :
    (∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      sepPred Eq (domainRel v e) rs) ↔
    ∃ ds : List (DFA A), ds.length ≤ m ∧ coverPred v e ds := by
  constructor
  · rintro ⟨rs,hr,hs⟩
    apply (diag_budget_pred v e m).mp
    exact ⟨rs,hr,(fun u w he => hs.1 u w he.2.2),hs.2⟩
  · rintro ⟨ds,hd,h⟩
    cases ds with
    | nil =>
      obtain ⟨w,hw⟩ := hne
      obtain ⟨d,hm,_⟩ := h.1 w hw
      simp at hm
    | cons d ds =>
      let d' := disj d (complement v)
      let xs := d'::ds
      have hx (w : List A) (hw : acc v w) : acc d' w ↔ acc d w := by
        rw [show d' = disj d (complement v) by rfl,disj_ok,complement_ok]
        simp [hw]
      have cover (w : List A) : ∃ p ∈ xs, acc p w := by
        by_cases hw : acc v w
        · obtain ⟨x,hx',ha⟩ := h.1 w hw
          rcases List.mem_cons.mp hx' with rfl|hx'
          · exact ⟨d',List.mem_cons_self,(hx w hw).mpr ha⟩
          · exact ⟨x,List.mem_cons_of_mem _ hx',ha⟩
        · exact ⟨d',List.mem_cons_self,(disj_ok _ _ _).mpr (Or.inr ((complement_ok _ _).mpr hw))⟩
      refine ⟨xs.map (fun d => (d,d)),by simpa [xs] using hd,?_⟩
      constructor
      · intro u w he
        subst w
        obtain ⟨p,hp,ha⟩ := cover u
        exact ⟨(p,p),List.mem_map.mpr ⟨p,hp,rfl⟩,ha,ha⟩
      · intro u w he
        obtain ⟨hu,hw,he⟩ := he
        rintro ⟨pq,hp,ha,hb⟩
        obtain ⟨p,hpProof,rfl⟩ := List.mem_map.mp hp
        have hp' : p ∈ d'::ds := hpProof
        rcases List.mem_cons.mp hp' with hform|hp'
        · rw [hform] at ha hb
          exact h.2 d List.mem_cons_self u w hu hw ((hx u hu).mp ha) ((hx w hw).mp hb) he
        · exact h.2 p (List.mem_cons_of_mem _ hp') u w hu hw ha hb he

theorem full_diag_budget (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (m : Nat)
    (hne : ∃ w, acc v w) :
    (∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      recognizedSep (eqDFA a) (within v e) rs) ↔
    ∃ ds : List (DFA A), ds.length ≤ m ∧ colorCover v e ds := by
  simpa only [sepPred, recognizedSep, domainRel, within_zip, eqDFA_zip, coverPred, colorCover]
    using full_diag_budget_pred v (fun u w => acc e (zipPad u w)) m hne

#print axioms edge_diag_exact_pred
#print axioms edge_diag_restricted_exact_pred
#print axioms diag_budget_pred
#print axioms full_diag_budget_pred
#print axioms edge_diag_exact
#print axioms edge_diag_restricted_exact
#print axioms full_diag_budget
end Machines
