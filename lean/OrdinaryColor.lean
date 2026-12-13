import Enumeration

namespace Machines
variable {A : Type}

def properOn {k : Nat} (v : DFA A) (e : DFA (PadPair A)) (n : Nat)
    (f : List A → Fin k) : Prop :=
  ∀ u w, u.length ≤ n → w.length ≤ n → acc v u → acc v w →
    acc e (zipPad u w) → f u ≠ f w

def localColorValid (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (k n : Nat) : Bool :=
  let _ := a.eq
  let l := (words a n).filter (fun w => v.out (w.foldl v.step v.init))
  (fnList (finTable (k+1)) 0 l).any (fun f => l.all (fun u => l.all (fun w =>
    !e.out ((zipPad u w).foldl e.step e.init) || decide (f u ≠ f w))))

private theorem vectors_has_length (p : List A) (n : Nat) (w : List A) (hw : w ∈ Checks.vectors p n) :
    w.length = n := by
  induction n generalizing w with
  | zero => simpa [Checks.vectors] using hw
  | succ n ih =>
    obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    simp [ih x hx]

theorem words_sound (a : Table A) (n : Nat) (w : List A) (hw : w ∈ words a n) :
    w.length ≤ n := by
  obtain ⟨m,hm,hw⟩ := List.mem_flatMap.mp hw
  have hl := vectors_has_length a.values m w hw
  have hm := List.mem_range.mp hm
  omega

theorem localColorValid_correct (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (k n : Nat) :
    localColorValid a v e k n = true ↔ ∃ f : List A → Fin (k+1), properOn v e n f := by
  simp only [localColorValid,List.any_eq_true,List.all_eq_true,List.mem_filter,Bool.or_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨f,_,hf⟩
    refine ⟨f,?_⟩
    intro u w hu hw vu vw he
    have hall := hf u ⟨words_complete a n u hu,vu⟩ w ⟨words_complete a n w hw,vw⟩
    exact hall.resolve_left (fun h => h he)
  · rintro ⟨f,hf⟩
    let _ := a.eq
    let l := (words a n).filter (fun w => v.out (w.foldl v.step v.init))
    obtain ⟨g,hg,hag⟩ := fnList_covers (finTable (k+1)) 0 l f
    refine ⟨g,hg,?_⟩
    intro u hu w hw
    by_cases he : acc e (zipPad u w)
    · have hgu := hag u (List.mem_filter.mpr hu)
      have hgw := hag w (List.mem_filter.mpr hw)
      exact Or.inr (hgu.symm ▸ hgw.symm ▸
        hf u w (words_sound a _ _ hu.1) (words_sound a _ _ hw.1) hu.2 hw.2 he)
    · exact Or.inl he

private def layer (a : Table A) : Nat → List (List A)
  | 0 => []
  | n+1 => words a n

private theorem layer_sub (a : Table A) (n : Nat) (w : List A) (h : w ∈ layer a n) :
    w ∈ layer a (n+1) := by
  cases n with
  | zero => simp [layer] at h
  | succ n => exact words_complete a _ _ (Nat.le_succ_of_le (words_sound a _ _ h))

private def agree {B : Type} (l : List (List A)) (f g : List A → B) : Prop :=
  ∀ w ∈ l, f w = g w

private def viable (a : Table A) (v : DFA A) (e : DFA (PadPair A)) {k n : Nat}
    (f : List A → Fin (k+1)) : Prop :=
  ∀ m, ∃ g, properOn v e m g ∧ agree (layer a n) f g

private theorem all_cutoffs {T : Type} (l : List T) (P : T → Nat → Prop)
    (h : ∀ t ∈ l, ∃ b, P t b) :
    ∃ B, ∀ t ∈ l, ∃ b ≤ B, P t b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons t l ih =>
    obtain ⟨a,ha⟩ := h t List.mem_cons_self
    obtain ⟨b,hb⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨a+b,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨a,by omega,ha⟩
    · obtain ⟨m,hm,hh⟩ := hb x hx
      exact ⟨m,by omega,hh⟩

private theorem proper_mono {v : DFA A} {e : DFA (PadPair A)} {n m k : Nat}
    {f : List A → Fin k} (h : properOn v e m f) (hm : n ≤ m) : properOn v e n f :=
  fun u w hu hw => h u w (Nat.le_trans hu hm) (Nat.le_trans hw hm)

private theorem viable_succ (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    {k n : Nat} (f : List A → Fin (k+1)) (hf : viable a v e (n:=n) f) :
    ∃ f' : List A → Fin (k+1), viable a v e (n:=n+1) f' ∧ agree (layer a n) f f' := by
  let _ := a.eq
  let opts := fnList (finTable (k+1)) 0 (layer a (n+1))
  apply Classical.byContradiction
  intro hn
  have hb (g : List A → Fin (k+1)) (hg : g ∈ opts) :
      ∃ m, ¬ ∃ u, properOn v e m u ∧ agree (layer a n) f u ∧ agree (layer a (n+1)) g u := by
    by_cases ha : agree (layer a n) f g
    · have hnv : ¬ viable a v e (n:=n+1) g := fun h => hn ⟨g,h,ha⟩
      apply Classical.byContradiction
      intro hh
      apply hnv
      intro m
      apply Classical.byContradiction
      intro hno
      apply hh
      exact ⟨m,fun ⟨u,hu,_,hgu⟩ => hno ⟨u,hu,hgu⟩⟩
    · refine ⟨0,?_⟩
      rintro ⟨u,_,hfu,hgu⟩
      apply ha
      intro w hw
      exact (hfu w hw).trans (hgu w (layer_sub a n w hw)).symm
  obtain ⟨B,hB⟩ := all_cutoffs opts _ hb
  obtain ⟨u,hu,hfu⟩ := hf B
  obtain ⟨g,hg,hgu⟩ := fnList_covers (finTable (k+1)) 0 (layer a (n+1)) u
  obtain ⟨m,hm,hcontr⟩ := hB g hg
  exact hcontr ⟨u,proper_mono hu hm,hfu,hgu⟩

private noncomputable def stages (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (k : Nat) (H : ∀ m, ∃ f : List A → Fin (k+1), properOn v e m f) :
    (n : Nat) → {f : List A → Fin (k+1) // viable a v e (n:=n) f}
  | 0 => ⟨fun _ => 0, fun m => by
      obtain ⟨f,h⟩ := H m
      exact ⟨f,h,by simp [layer,agree]⟩⟩
  | n+1 =>
    let p := stages a v e k H n
    let ex := viable_succ a v e p.val p.property
    ⟨Classical.choose ex,(Classical.choose_spec ex).1⟩

private theorem stages_agree (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (k : Nat) (H : ∀ m, ∃ f : List A → Fin (k+1), properOn v e m f) (n : Nat) :
    agree (layer a n) (stages a v e k H n).val (stages a v e k H (n+1)).val :=
  (Classical.choose_spec (viable_succ a v e _ (stages a v e k H n).property)).2

private theorem stages_mono (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (k : Nat) (H : ∀ m, ∃ f : List A → Fin (k+1), properOn v e m f)
    {b n : Nat} (h : b ≤ n) (w : List A) (hw : w ∈ layer a b) :
    (stages a v e k H b).val w = (stages a v e k H n).val w := by
  have aux : ∀ m, w ∈ layer a (b + m) ∧
      (stages a v e k H b).val w = (stages a v e k H (b+m)).val w := by
    intro m
    induction m with
    | zero => exact ⟨hw,rfl⟩
    | succ m ih =>
      exact ⟨layer_sub a _ w ih.1, ih.2.trans (stages_agree a v e k H (b+m) w ih.1)⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (aux m).2

def properColor {k : Nat} (v : DFA A) (e : DFA (PadPair A))
    (f : List A → Fin k) : Prop :=
  ∀ u w, acc v u → acc v w → acc e (zipPad u w) → f u ≠ f w

theorem finite_color_compact (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (k : Nat) :
    (∀ n, ∃ f : List A → Fin (k+1), properOn v e n f) ↔
      ∃ f : List A → Fin (k+1), properColor v e f := by
  constructor
  · intro H
    let f := fun w : List A => (stages a v e k H (w.length+1)).val w
    refine ⟨f,?_⟩
    intro u w hu hw he
    let m := max u.length w.length
    have bu : u.length ≤ m := Nat.le_max_left _ _
    have bw : w.length ≤ m := Nat.le_max_right _ _
    have hsu : f u = (stages a v e k H (m+1)).val u :=
      stages_mono a v e k H (by omega) u (words_complete a _ _ (Nat.le_refl _))
    have hsw : f w = (stages a v e k H (m+1)).val w :=
      stages_mono a v e k H (by omega) w (words_complete a _ _ (Nat.le_refl _))
    obtain ⟨g,hg,hag⟩ := (stages a v e k H (m+1)).property m
    rw [hsu,hsw,hag u (words_complete a _ _ bu),hag w (words_complete a _ _ bw)]
    exact hg u w bu bw hu hw he
  · rintro ⟨f,hf⟩ n
    exact ⟨f,fun u w _ _ => hf u w⟩

/-- The concrete computable witnesses give the Sigma-two upper bound;
    this does not assert a Sigma-two hardness lower bound. -/
theorem fc_sigma_two (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    (∃ k, ∀ n, localColorValid a v e k n = true) ↔
      ∃ k, ∃ f : List A → Fin (k+1), properColor v e f := by
  simp only [localColorValid_correct]
  exact exists_congr (fun k => finite_color_compact a v e k)

#print axioms fc_sigma_two
end Machines
