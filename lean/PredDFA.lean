import TapePatterns
import ColoringDecision

namespace VariablePred
open Machines
variable {A : Type}

def tail (d : DFA (PadPair A)) (s : d.S) : DFA A :=
  ⟨d.S,d.tab,s,fun q a => d.step q (none,some a),d.out⟩

def fromState (a : Table A) (d : DFA (PadPair A)) : DFA (PadPair A) :=
  { d with out := fun s => nonemptyFast a (tail d s) }

def flip (d : DFA (PadPair A)) : DFA (PadPair A) :=
  { d with step := fun s x => d.step s x.swap }

theorem map_swap_zip (u v : List A) : (u.zip v).map Prod.swap = v.zip u := by
  induction u generalizing v with
  | nil => simp
  | cons x u ih => cases v <;> simp [ih,Prod.swap]

theorem tail_ok (a : Table A) (d : DFA (PadPair A)) (w : List (PadPair A)) :
    acc (fromState a d) w ↔ ∃ s : List A, acc d (w ++ s.map (fun y => (none,some y))) := by
  change nonemptyFast a (tail d (w.foldl d.step d.init)) = true ↔ _
  rw [nonemptyFast_correct]
  apply exists_congr
  intro s
  simp only [acc,tail,List.foldl_append]
  have aux : ∀ q : d.S, s.foldl (fun q a => d.step q (none,some a)) q =
      (s.map (fun y => (none,some y))).foldl d.step q := by
    induction s with
    | nil => intro q; rfl
    | cons b bs ih => intro q; exact ih _
  rw [aux]

theorem flip_ok (d : DFA (PadPair A)) (u v : List (Option A)) :
    acc (flip d) (u.zip v) ↔ acc d (v.zip u) := by
  rw [←map_swap_zip u v]
  have h : ∀ (xs : List (PadPair A)) (s : d.S),
    xs.foldl (fun s x => d.step s (Prod.swap x)) s = (xs.map Prod.swap).foldl d.step s := by
    intro xs s
    induction xs generalizing s with
    | nil => rfl
    | cons x l ih => exact ih _
  simp only [acc,flip,h]

def rawPred (a : Table A) (d : DFA (PadPair A)) : DFA A :=
  skip (fun x => some (some x))
    (proj (optionTable a) (universal (Option A)) (flip (fromState a d)))

theorem wrap_list (x : List A) : x.filterMap (fun a => some (some a)) = x.map some := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem rawPred_ok (a : Table A) (d : DFA (PadPair A)) (x : List A) :
    acc (rawPred a d) x ↔ ∃ (pre : List (Option A)) (suffix : List A),
      pre.length = x.length ∧ acc d ((x.map some).zip pre ++ suffix.map (fun y => (none,some y))) := by
  rw [rawPred,skip_ok,wrap_list,project]
  simp only [List.length_map,acc,universal] -- simplify the unrestricted right-track guard
  change (∃ y : List (Option A), y.length = x.length ∧
    True ∧ acc (flip (fromState a d)) (y.zip (x.map some))) ↔ _
  simp only [true_and,flip_ok,tail_ok]
  constructor
  · rintro ⟨y,h,z,hz⟩
    exact ⟨y,z,h,hz⟩
  · rintro ⟨y,z,h,hz⟩
    exact ⟨y,h,z,hz⟩

def eligible (d : DFA (PadPair A)) (p : DFA A) : DFA (PadPair A) :=
  conj (legalPairDFA A) (conj d (skip Prod.snd p))

def predDFA (a : Table A) (v : DFA A) (d : DFA (PadPair A)) (p : DFA A) : DFA A :=
  conj v (rawPred a (eligible d p))

theorem canonical_split (x y : List A) : ∃ (ys : List (Option A)) (ys' : List A),
    ys.length = x.length ∧ zipPad x y = (x.map some).zip ys ++ ys'.map (fun y => (none,some y)) := by
  induction x generalizing y with
  | nil =>
    have h (t : List A) : zipPad [] t = t.map (fun y => (none,some y)) := by
      induction t with
      | nil => simp [zipPad]
      | cons a t ih => simp [zipPad,ih]
    exact ⟨[],y,rfl,h y⟩
  | cons a x ih =>
    cases y with
    | nil =>
      obtain ⟨s,t,hs,ht⟩ := ih []
      exact ⟨none::s,t,by simp [hs],by simp [zipPad,ht]⟩
    | cons b y =>
      obtain ⟨s,t,hs,ht⟩ := ih y
      exact ⟨some b::s,t,by simp [hs],by simp [zipPad,ht]⟩

theorem left_zeros (s : List A) : (s.map (fun (a : A) => ((none : Option A),some a))).filterMap Prod.fst = [] := by
  induction s with
  | nil => rfl
  | cons a s ih => exact ih

theorem left_some (x : List A) : (x.map some).filterMap id = x := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [ih]

theorem predDFA_ok (a : Table A) (v : DFA A) (d : DFA (PadPair A)) (p : DFA A) (x : List A) :
    acc (predDFA a v d p) x ↔ acc v x ∧
      ∃ y, acc p y ∧ acc d (RawOverlap.logicalConv x y) := by
  rw [predDFA,both,rawPred_ok]
  simp only [TapePatterns.logicalConv_eq]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨s,t,h,ha⟩
    rw [eligible,both,both,legalPairDFA_correct,skip_ok] at ha
    obtain ⟨⟨u,y,hu⟩,hd,hp⟩ := ha
    have hx := congrArg (List.filterMap Prod.fst) hu
    have ht := (TapePatterns.zipPad_projections u y).1
    rw [ht,List.filterMap_append,left_zeros,List.append_nil] at hx
    change List.filterMap (id ∘ Prod.fst) ((x.map some).zip s) = u at hx
    rw [←List.filterMap_map,List.map_fst_zip (by simp [h]),left_some] at hx
    rw [hu] at hd hp
    rw [(TapePatterns.zipPad_projections u y).2] at hp
    exact ⟨y,hp,hx ▸ hd⟩
  · rintro ⟨y,hp,hd⟩
    obtain ⟨s,t,hs,ht⟩ := canonical_split x y
    refine ⟨s,t,hs,?_⟩
    rw [←ht,eligible,both,both,legalPairDFA_correct,skip_ok]
    rw [(TapePatterns.zipPad_projections x y).2]
    exact ⟨⟨x,y,rfl⟩,hd,hp⟩

end VariablePred
