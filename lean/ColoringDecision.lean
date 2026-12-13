import CliqueDecision

namespace Machines
variable {A : Type}

abbrev PadPair (A : Type) := Option A × Option A

def asCol (p : PadPair A) : Col A 2 := fun i => if i.val = 0 then p.1 else p.2

private theorem finTwo (i : Fin 2) : i=0 ∨ i=1 := by
  have hi := i.isLt
  by_cases h : i.val=0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (show i.val=1 by omega))

@[simp] theorem asCol_zero (p : PadPair A) : asCol p 0 = p.1 := rfl
@[simp] theorem asCol_one (p : PadPair A) : asCol p 1 = p.2 := rfl

private theorem nonblank_two (p : PadPair A) :
    (∃ i, (asCol p i).isSome = true) ↔ (p.1.isSome || p.2.isSome) = true := by
  simp only [Bool.or_eq_true]
  constructor
  · rintro ⟨i,hi⟩
    rcases finTwo i with rfl|rfl
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

private theorem stopped_two (seen : Fin 2 → Bool) (p : PadPair A) :
    (∀ i, seen i = true → asCol p i = none) ↔
      (seen 0 = true → p.1 = none) ∧ (seen 1 = true → p.2 = none) := by
  constructor
  · exact fun h => ⟨h 0,h 1⟩
  · rintro ⟨h0,h1⟩ i
    rcases finTwo i with rfl|rfl
    · exact h0
    · exact h1

private theorem legal_zipPad (u v : List A) (seen : Fin 2 → Bool)
    (hu : seen 0 = true → u = []) (hv : seen 1 = true → v = []) :
    legalFrom seen ((zipPad u v).map asCol) := by
  cases u with
  | nil =>
    cases v with
    | nil => simp [zipPad,legalFrom]
    | cons b bs =>
      simp only [zipPad,List.map_cons,legalFrom,nonblank_two,stopped_two]
      refine ⟨rfl,⟨?_,?_⟩,?_⟩
      · simp
      · intro h
        exact False.elim (List.noConfusion (hv h))
      · apply legal_zipPad [] bs
        · simp
        · simp
  | cons b bs =>
    cases v with
    | nil =>
      simp only [zipPad,List.map_cons,legalFrom,nonblank_two,stopped_two]
      refine ⟨rfl,⟨?_,?_⟩,?_⟩
      · intro h
        exact False.elim (List.noConfusion (hu h))
      · simp
      · apply legal_zipPad bs []
        · simp
        · simp
    | cons c cs =>
      simp only [zipPad,List.map_cons,legalFrom,nonblank_two,stopped_two]
      refine ⟨rfl,⟨?_,?_⟩,?_⟩
      · intro h
        exact False.elim (List.noConfusion (hu h))
      · intro h
        exact False.elim (List.noConfusion (hv h))
      · apply legal_zipPad bs cs
        · simp
        · simp
termination_by u.length + v.length

private theorem pairView_recover (w : List (PadPair A)) (seen : Fin 2 → Bool)
    (h : legalFrom seen (w.map asCol)) :
    pairView (w.map asCol) 0 1 = w := by
  induction w generalizing seen with
  | nil => rfl
  | cons p w ih =>
    have hl := h.2.2
    have hd := ih _ hl
    have hn := (nonblank_two p).mp h.1
    rcases p with ⟨x,y⟩
    cases x <;> cases y <;> simp_all [List.filterMap_cons,pairCol]

def legalPairDFA (A : Type) : DFA (PadPair A) :=
  skip (fun p => some (asCol p)) (legalDFA A 2)

theorem legalPairDFA_correct (w : List (PadPair A)) :
    acc (legalPairDFA A) w ↔ ∃ u v, w = zipPad u v := by
  rw [legalPairDFA,skip_ok]
  have hm : w.filterMap (fun p => some (asCol p)) = w.map asCol := by
    induction w with
    | nil => rfl
    | cons p w ih => simp [List.filterMap_cons,ih]
  rw [hm,legalDFA_correct]
  constructor
  · intro h
    exact ⟨row (w.map asCol) 0,row (w.map asCol) 1,
      (pairView_recover w _ h).symm.trans (projection_correct _ _ h 0 1)⟩
  · rintro ⟨u,v,rfl⟩
    exact legal_zipPad u v (fun _ => false) (by simp) (by simp)

private theorem zipPad_project (u v : List A) :
    (zipPad u v).filterMap Prod.fst = u ∧ (zipPad u v).filterMap Prod.snd = v := by
  cases u with
  | nil => cases v with
    | nil => simp [zipPad]
    | cons b bs =>
      have h := zipPad_project [] bs
      simp [zipPad,List.filterMap_cons,h.1,h.2]
  | cons a as => cases v with
    | nil =>
      have h := zipPad_project as []
      simp [zipPad,List.filterMap_cons,h.1,h.2]
    | cons b bs =>
      have h := zipPad_project as bs
      simp [zipPad,List.filterMap_cons,h.1,h.2]
termination_by u.length + v.length

def emptyDFA (A : Type) : DFA A := complement (universal A)
def disj (p q : DFA A) : DFA A := complement (conj (complement p) (complement q))

theorem disj_ok (p q : DFA A) (w : List A) :
    acc (disj p q) w ↔ acc p w ∨ acc q w := by
  simp only [disj,complement_ok,both]
  constructor
  · intro h
    by_cases hp : acc p w
    · exact Or.inl hp
    · apply Or.inr
      apply Classical.byContradiction
      intro hq
      exact h ⟨hp,hq⟩
  · rintro (hp|hq) ⟨hnp,hnq⟩
    · exact hnp hp
    · exact hnq hq

def disjAll (l : List (DFA A)) : DFA A := l.foldr disj (emptyDFA A)

theorem disjAll_ok (l : List (DFA A)) (w : List A) :
    acc (disjAll l) w ↔ ∃ d ∈ l, acc d w := by
  induction l with
  | nil =>
    change acc (emptyDFA A) w ↔ _
    rw [emptyDFA,complement_ok]
    simp [universal,acc]
  | cons d l ih =>
    change acc (disj d (disjAll l)) w ↔ _
    rw [disj_ok,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨p,hp,h⟩)
      · exact ⟨d,Or.inl rfl,h⟩
      · exact ⟨p,Or.inr hp,h⟩
    · rintro ⟨p,rfl|hp,ha⟩
      · exact Or.inl ha
      · exact Or.inr ⟨p,hp,ha⟩

def rectangle (p q : DFA A) : DFA (PadPair A) := conj (skip Prod.fst p) (skip Prod.snd q)

theorem rectangle_zip (p q : DFA A) (u v : List A) :
    acc (rectangle p q) (zipPad u v) ↔ acc p u ∧ acc q v := by
  simp only [rectangle,both,skip_ok,(zipPad_project u v).1,(zipPad_project u v).2]

def rectangles (l : List (DFA A × DFA A)) : DFA (PadPair A) :=
  disjAll (l.map (fun (p,q) => rectangle p q))

theorem rectangles_zip (l : List (DFA A × DFA A)) (u v : List A) :
    acc (rectangles l) (zipPad u v) ↔ ∃ pq ∈ l, acc pq.1 u ∧ acc pq.2 v := by
  rw [rectangles,disjAll_ok]
  constructor
  · rintro ⟨d,hd,ha⟩
    obtain ⟨⟨p,q⟩,hl,rfl⟩ := List.mem_map.mp hd
    exact ⟨(p,q),hl,(rectangle_zip _ _ _ _).mp ha⟩
  · rintro ⟨⟨p,q⟩,hl,ha⟩
    exact ⟨_,List.mem_map.mpr ⟨(p,q),hl,rfl⟩,(rectangle_zip _ _ _ _).mpr ha⟩

def separatorValid (a : Table A) (r₁ r₂ : DFA (PadPair A))
    (l : List (DFA A × DFA A)) : Bool :=
  let a₂ := prod (optionTable a) (optionTable a)
  let legal := legalPairDFA A
  includesFast a₂ (conj legal r₁) (rectangles l) &&
    !(nonemptyFast a₂ (conj legal (conj r₂ (rectangles l))))

def recognizedSep (r₁ r₂ : DFA (PadPair A)) (l : List (DFA A × DFA A)) : Prop :=
  (∀ u v, acc r₁ (zipPad u v) → ∃ pq ∈ l, acc pq.1 u ∧ acc pq.2 v) ∧
  (∀ u v, acc r₂ (zipPad u v) → ¬ ∃ pq ∈ l, acc pq.1 u ∧ acc pq.2 v)

theorem separatorValid_correct (a : Table A) (r₁ r₂ : DFA (PadPair A))
    (l : List (DFA A × DFA A)) : separatorValid a r₁ r₂ l = true ↔ recognizedSep r₁ r₂ l := by
  simp only [separatorValid, Bool.and_eq_true, includesFast_correct, both,
    Bool.not_eq_true', ← Bool.not_eq_true, nonemptyFast_correct, not_exists, legalPairDFA_correct]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro u v h
      exact (rectangles_zip _ _ _).mp (h₁ _ ⟨⟨u,v,rfl⟩,h⟩)
    · intro u v h hmem
      exact h₂ _ ⟨⟨u,v,rfl⟩,h,(rectangles_zip _ _ _).mpr hmem⟩
  · rintro ⟨h₁,h₂⟩
    constructor
    · rintro w ⟨⟨u,v,rfl⟩,h⟩
      exact (rectangles_zip _ _ _).mpr (h₁ u v h)
    · rintro w ⟨⟨u,v,rfl⟩,h,hm⟩
      exact h₂ u v h ((rectangles_zip _ _ _).mp hm)


def within (v : DFA A) (e : DFA (PadPair A)) : DFA (PadPair A) :=
  conj (rectangle v v) e

theorem within_zip (v : DFA A) (e : DFA (PadPair A)) (u w : List A) :
    acc (within v e) (zipPad u w) ↔ acc v u ∧ acc v w ∧ acc e (zipPad u w) := by
  simp only [within,both,rectangle_zip, and_assoc]

def eqDFA (a : Table A) : DFA (PadPair A) := complement (diffDFA a)

theorem eqDFA_zip (a : Table A) (u v : List A) :
    acc (eqDFA a) (zipPad u v) ↔ u = v := by
  simp [eqDFA,complement_ok,diffDFA_zip]

def colorCover (v : DFA A) (e : DFA (PadPair A)) (classes : List (DFA A)) : Prop :=
  (∀ u, acc v u → ∃ d ∈ classes, acc d u) ∧
  (∀ d ∈ classes, ∀ u w, acc v u → acc v w → acc d u → acc d w →
    ¬ acc e (zipPad u w))

def independentValid (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (d : DFA A) : Bool :=
  let a₂ := prod (optionTable a) (optionTable a)
  !(nonemptyFast a₂ (conj (legalPairDFA A) (conj (within v e) (rectangle d d))))

theorem independentValid_correct (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (d : DFA A) :
    independentValid a v e d = true ↔
      ∀ u w, acc v u → acc v w → acc d u → acc d w → ¬ acc e (zipPad u w) := by
  simp only [independentValid, Bool.not_eq_true', ← Bool.not_eq_true, nonemptyFast_correct,
    not_exists,both,legalPairDFA_correct]
  constructor
  · intro h u w hu hw cu cw he
    exact h _ ⟨⟨u,w,rfl⟩,(within_zip _ _ _ _).mpr ⟨hu,hw,he⟩,
      (rectangle_zip _ _ _ _).mpr ⟨cu,cw⟩⟩
  · rintro h a ⟨⟨u,w,rfl⟩,ve,dd⟩
    obtain ⟨hu,hw,he⟩ := (within_zip _ _ _ _).mp ve
    obtain ⟨cu,cw⟩ := (rectangle_zip _ _ _ _).mp dd
    exact h u w hu hw cu cw he

def coverValid (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (classes : List (DFA A)) : Bool :=
  includesFast a v (disjAll classes) && classes.all (independentValid a v e)

theorem coverValid_correct (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (classes : List (DFA A)) :
    coverValid a v e classes = true ↔ colorCover v e classes := by
  simp only [coverValid,colorCover,Bool.and_eq_true,includesFast_correct,
    disjAll_ok,List.all_eq_true,independentValid_correct]

/-- Select the first class; this is a computable refinement, not Choice. -/
def firstClasses : List (DFA A) → List (DFA A)
  | [] => []
  | d::ds => d :: (firstClasses ds).map (fun x => conj x (complement d))

theorem firstClasses_length (ds : List (DFA A)) : (firstClasses ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [firstClasses,ih]

theorem firstClasses_cover (ds : List (DFA A)) (w : List A) :
    (∃ d ∈ firstClasses ds, acc d w) ↔ (∃ d ∈ ds, acc d w) := by
  induction ds with
  | nil => simp [firstClasses]
  | cons d ds ih =>
    simp only [firstClasses,List.mem_cons]
    constructor
    · rintro ⟨x,rfl|hx,ha⟩
      · exact ⟨x,Or.inl rfl,ha⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        obtain ⟨z,hz,hw⟩ := ih.mp ⟨y,hy,(both _ _ _).mp ha |>.1⟩
        exact ⟨z,Or.inr hz,hw⟩
    · rintro ⟨x,rfl|hx,ha⟩
      · exact ⟨x,Or.inl rfl,ha⟩
      · by_cases hd : acc d w
        · exact ⟨d,Or.inl rfl,hd⟩
        · obtain ⟨y,hy,hw⟩ := ih.mpr ⟨x,hx,ha⟩
          exact ⟨_,Or.inr (List.mem_map.mpr ⟨y,hy,rfl⟩),
            (both _ _ _).mpr ⟨hw,(complement_ok _ _).mpr hd⟩⟩

theorem firstClasses_sub (ds : List (DFA A)) (d : DFA A) (h : d ∈ firstClasses ds) :
    ∃ d0 ∈ ds, ∀ w, acc d w → acc d0 w := by
  induction ds generalizing d with
  | nil => simp [firstClasses] at h
  | cons x xs ih =>
    have he : d = x ∨ d ∈ (firstClasses xs).map (fun y => conj y (complement x)) := List.mem_cons.mp h
    rcases he with rfl|he
    · exact ⟨d, List.mem_cons_self, fun _ h => h⟩
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
      obtain ⟨y0,h0,hs⟩ := ih y hy
      exact ⟨y0,List.mem_cons_of_mem x h0,fun w h => hs w ((both _ _ _).mp h).1⟩

theorem firstClasses_independent (v : DFA A) (e : DFA (PadPair A))
    (ds : List (DFA A)) (h : colorCover v e ds) : colorCover v e (firstClasses ds) := by
  constructor
  · exact fun w hw => (firstClasses_cover _ _).mpr (h.1 w hw)
  · intro d hd u w hu hw cu cw
    obtain ⟨z,hz,hs⟩ := firstClasses_sub ds d hd
    exact h.2 z hz u w hu hw (hs u cu) (hs w cw)

theorem firstClasses_disjoint (ds : List (DFA A)) (w : List A) :
    ((firstClasses ds).filter (fun d => d.out (w.foldl d.step d.init))).length ≤ 1 := by
  induction ds with
  | nil => simp [firstClasses]
  | cons d ds ih =>
    have he (x : DFA A) :
        (conj x (complement d)).out (w.foldl (conj x (complement d)).step (conj x (complement d)).init) =
          (x.out (w.foldl x.step x.init) && !d.out (w.foldl d.step d.init)) := by
      apply Bool.eq_iff_iff.mpr
      change acc (conj x (complement d)) w ↔ _
      rw [both,complement_ok,Bool.and_eq_true]
      simp [acc]
    simp only [firstClasses,List.filter_cons,List.filter_map,he,Function.comp_def]
    cases hd : d.out (w.foldl d.step d.init) <;> simp [hd,ih]

/-- Exact rectangle-count transfer in the diagonal-to-edge direction. -/
theorem diag_budget (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (m : Nat) :
    (∃ rs : List (DFA A × DFA A), rs.length ≤ m ∧
      recognizedSep (within v (eqDFA a)) (within v e) rs) ↔
    ∃ ds : List (DFA A), ds.length ≤ m ∧ colorCover v e ds := by
  constructor
  · rintro ⟨rs,hr,hs⟩
    refine ⟨rs.map (fun (p,q) => conj p q),by simp [hr],?_,?_⟩
    · intro u hu
      obtain ⟨⟨p,q⟩,hm,hy⟩ := hs.1 u u ((within_zip _ _ _ _).mpr ⟨hu,hu,(eqDFA_zip _ _ _).mpr rfl⟩)
      exact ⟨_,List.mem_map.mpr ⟨(p,q),hm,rfl⟩,(both _ _ _).mpr hy⟩
    · intro d hd u w hu hw cu cw he
      obtain ⟨⟨p,q⟩,hm,rfl⟩ := List.mem_map.mp hd
      exact hs.2 u w ((within_zip _ _ _ _).mpr ⟨hu,hw,he⟩)
        ⟨(p,q),hm,((both _ _ _).mp cu).1,((both _ _ _).mp cw).2⟩
  · rintro ⟨ds,hn,h⟩
    refine ⟨ds.map (fun d => (d,d)),by simp [hn],?_,?_⟩
    · intro u w hd
      obtain ⟨hu,_,he⟩ := (within_zip _ _ _ _).mp hd
      have hh := (eqDFA_zip _ _ _).mp he
      subst w
      obtain ⟨d,hm,hc⟩ := h.1 u hu
      exact ⟨(d,d),List.mem_map.mpr ⟨d,hm,rfl⟩,hc,hc⟩
    · intro u w hd hex
      obtain ⟨hu,hw,he⟩ := (within_zip _ _ _ _).mp hd
      obtain ⟨pq,hm,hp,hq⟩ := hex
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      exact h.2 d hd u w hu hw hp hq he

/-- Build a regular partition into the membership signatures of all given tests. -/
def signatureClasses : List (DFA A) → List (DFA A)
  | [] => [universal A]
  | d::ds => (signatureClasses ds).flatMap
    (fun x => [conj d x,conj (complement d) x])

theorem signatures_cover (ds : List (DFA A)) (u : List A) :
    ∃ d ∈ signatureClasses ds, acc d u := by
  induction ds with
  | nil => exact ⟨_,List.mem_cons_self,rfl⟩
  | cons d ds ih =>
    obtain ⟨x,hx,hu⟩ := ih
    by_cases hh : acc d u
    · exact ⟨_,List.mem_flatMap.mpr ⟨x,hx,List.mem_cons_self⟩,(both _ _ _).mpr ⟨hh,hu⟩⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨x,hx,by simp⟩,(both _ _ _).mpr ⟨(complement_ok _ _).mpr hh,hu⟩⟩

theorem signatures_agree (ds : List (DFA A)) (d : DFA A) (hd : d ∈ signatureClasses ds)
    (u w : List A) (cu : acc d u) (cw : acc d w) :
    ∀ c ∈ ds, acc c u ↔ acc c w := by
  induction ds generalizing d with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hd
    intro p hp
    have hcase : d = conj c x ∨ d=conj (complement c) x := by simpa using he
    rcases hcase with rfl|rfl
    · obtain ⟨uc,ux⟩ := (both _ _ _).mp cu
      obtain ⟨wc,wx⟩ := (both _ _ _).mp cw
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨fun _ => wc,fun _ => uc⟩
      · exact ih x hx ux wx p hp
    · obtain ⟨uc,ux⟩ := (both _ _ _).mp cu
      obtain ⟨wc,wx⟩ := (both _ _ _).mp cw
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨fun h => False.elim ((complement_ok _ _).mp uc h), fun h => False.elim ((complement_ok _ _).mp wc h)⟩
      · exact ih x hx ux wx p hp

/-- The qualitative E-versus-diagonal equivalence, with equality on all words. -/
theorem edge_separator_iff (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    (∃ rs : List (DFA A × DFA A), recognizedSep (within v e) (eqDFA a) rs) ↔
    ∃ ds : List (DFA A), colorCover v e ds := by
  constructor
  · rintro ⟨rs,h⟩
    refine ⟨signatureClasses (rs.map Prod.fst),fun u _ => signatures_cover _ u,?_⟩
    intro d hd u w hu hw cu cw he
    obtain ⟨pq,hp,hpu,hqw⟩ := h.1 u w ((within_zip _ _ _ _).mpr ⟨hu,hw,he⟩)
    have heq := signatures_agree _ d hd u w cu cw pq.1 (List.mem_map.mpr ⟨pq,hp,rfl⟩)
    exact h.2 w w ((eqDFA_zip _ _ _).mpr rfl) ⟨pq,hp,heq.mp hpu,hqw⟩
  · rintro ⟨ds,h⟩
    refine ⟨ds.map (fun x => (x,complement x)),?_,?_⟩
    · intro u w he
      obtain ⟨hu,hw,he⟩ := (within_zip _ _ _ _).mp he
      obtain ⟨d,hd,hdu⟩ := h.1 u hu
      exact ⟨(d,complement d),List.mem_map.mpr ⟨d,hd,rfl⟩,hdu,
        (complement_ok _ _).mpr (fun hdw => h.2 d hd u w hu hw hdu hdw he)⟩
    · intro u w he hm
      have hh := (eqDFA_zip _ _ _).mp he
      subst w
      obtain ⟨pq,hp,hu,hv⟩ := hm
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hp
      exact (complement_ok _ _).mp hv hu

#print axioms separatorValid_correct
#print axioms coverValid_correct
#print axioms firstClasses_disjoint
#print axioms diag_budget
#print axioms edge_separator_iff
end Machines
