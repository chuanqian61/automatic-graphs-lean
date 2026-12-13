import FCRawSwitch
import FCCompiledSwitch

namespace FCRawSwitch
open Machines FCSwitch
variable {A : Type} {D : Source A} {L : Library}

/-- Only source-level assumptions. No hypothesis about the switch or its recognition. -/
structure Presentation (D : Source A) (L : Library) where
  name : (i : L.I) → (L.switch i).V → List A
  nonempty : ∀ i x, name i x ≠ []
  uniq : ∀ i, Function.Injective (name i)
  config : ∀ u, acc D.cfg u ↔ ∃ i x, name i x = u
  keys : ∀ i j x y, Same D (name i x) (name j y) ↔ i = j
  first : ∀ i x, acc D.init (name i x) ↔ x = (L.switch i).start
  final : ∀ i x, acc D.accept (name i x) ↔ (L.switch i).Accept x
  step : ∀ i x y, acc D.step ((name i x).zip (name i y)) ↔ (L.switch i).S x y

variable (P : Presentation D L)
def tag (b : Bool) (x : List A) : Word A := x.map (fun a => (b,a))

@[simp] theorem untag (b : Bool) (u : List A) : payload (tag b u) = u := by
  simp [payload,tag,Function.comp_def]

theorem retag {b : Bool} {x : Word A} (h : ∀ p ∈ x, p.1 = b) :
    tag b (payload x) = x := by
  simp only [payload,tag,List.map_map]
  convert List.map_id x using 1
  apply List.map_inj_left.mpr
  intro v hv
  exact Prod.ext (h v hv).symm rfl

theorem enabled (i : L.I) (x : (L.switch i).V) :
    HasSucc D (P.name i x) ↔ ∃ y, (L.switch i).S x y := by
  constructor
  · rintro ⟨u,hu,hy,hs⟩
    obtain ⟨j,y,rfl⟩ := (P.config u).mp hy
    cases (P.keys _ _ _ _).mp hu
    exact ⟨_,(P.step _ _ _).mp hs⟩
  · rintro ⟨y,h⟩
    exact ⟨_,(P.keys i i x y).mpr rfl,(P.config _).mpr ⟨i,y,rfl⟩,(P.step _ _ _).mpr h⟩

theorem validTag (b c : Bool) (i : L.I) (x : (L.switch i).V) :
    Valid D b (tag c (P.name i x)) ↔ c = b ∧ (b = true → ∃ y, (L.switch i).S x y) := by
  have hn := P.nonempty i x
  have hc : acc D.cfg (P.name i x) := (P.config _).mpr ⟨i,x,rfl⟩
  simp only [Valid,untag,enabled,hc,true_and]
  have hv : tag c (P.name i x) ≠ [] := by simpa [tag] using hn
  refine (and_iff_right hv).trans ?_
  apply and_congr_left
  intro _
  constructor
  · intro h
    obtain ⟨a,l,ha⟩ := List.exists_cons_of_ne_nil hn
    exact h (c,a) (by simp [tag,ha])
  · intro h p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact h

def code (i : L.I) : Vertex (L.switch i) → Word A
  | .inl x => tag false (P.name i x)
  | .inr x => tag true (P.name i x.val)

abbrev VAccept (D : Source A) (x : Word A) :=
  acc (deserializeDFA (alphabet D) (compiled D).1) x
abbrev EAccept (D : Source A) (x y : Word A) :=
  acc (deserializeDFA (cols D) (compiled D).2) (zipPad x y)

theorem legal (i : L.I) (x : Vertex (L.switch i)) : VAccept D (code P i x) := by
  rw [VAccept, vertexExact]
  cases x with
  | inl x => exact Or.inl ((validTag P _ _ _ _).mpr ⟨rfl,by simp⟩)
  | inr x => exact Or.inr ((validTag P _ _ _ _).mpr ⟨rfl,fun _ => x.property⟩)

include P in
theorem coverage (x : Word A) : VAccept D x ↔ ∃ i v, code P i v = x := by
  constructor
  · rw [VAccept,vertexExact]
    rintro (h|h)
    · obtain ⟨i,v,hv⟩ := (P.config _).mp h.2.2.1
      exact ⟨i, .inl v, by rw [code,hv,retag h.2.1]⟩
    · obtain ⟨i,v,hv⟩ := (P.config _).mp h.2.2.1
      have he := h.2.2.2 rfl
      rw [←hv,enabled] at he
      exact ⟨i,.inr ⟨v,he⟩,by rw [code,hv,retag h.2.1]⟩
  · rintro ⟨i,v,rfl⟩
    exact legal P i v

theorem graph (i : L.I) (x y : Vertex (L.switch i)) :
    EAccept D (code P i x) (code P i y) ↔ FCSwitch.Edge (L.switch i) x y := by
  rw [EAccept,edgeExact]
  cases x <;> cases y <;>
    simp [Edge,Arc,code,validTag,untag,P.keys,P.step,P.first,P.final,(P.uniq i).eq_iff,FCSwitch.Edge]
  · rename_i a b
    exact (and_iff_right b.property).trans (or_congr eq_comm Iff.rfl)
  · rename_i a b
    exact (and_iff_right a.property).trans (or_congr eq_comm Iff.rfl)

theorem apart (i j : L.I) (x : Vertex (L.switch i)) (y : Vertex (L.switch j))
    (h : EAccept D (code P i x) (code P j y)) : i = j := by
  rw [EAccept,edgeExact] at h
  have hh := h.1
  cases x <;> cases y <;> simp only [code,untag,P.keys] at hh <;> exact hh

#print axioms coverage
#print axioms graph
#print axioms apart

theorem nameEq {i j : L.I} {x : (L.switch i).V} {y : (L.switch j).V}
    (h : P.name i x = P.name j y) : i = j := by
  apply (P.keys _ _ x y).mp
  rw [← h]
  exact (P.keys i i x x).mpr rfl

theorem code_key {i j : L.I} {x : Vertex (L.switch i)} {y : Vertex (L.switch j)}
    (h : code P i x = code P j y) : i = j := by
  have hl := congrArg payload h
  cases x <;> cases y <;> simp only [code,untag] at hl <;> exact nameEq P hl

theorem different {i : L.I} (x y : (L.switch i).V) :
    tag false (P.name i x) ≠ tag true (P.name i y) := by
  intro h
  have hv := (validTag P false false i x).mpr ⟨rfl,by simp⟩
  rw [h, validTag] at hv
  exact Bool.noConfusion hv.1

theorem code_unique (i : L.I) : Function.Injective (code P i) := by
  intro x y h
  have h' := congrArg payload h
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      simp only [code,untag] at h'
      exact congrArg Sum.inl (P.uniq i h')
    | inr y => exact False.elim (different P x y.val h)
  | inr x =>
    cases y with
    | inl y => exact False.elim (different P y x.val h.symm)
    | inr y =>
      simp only [code,untag] at h'
      exact congrArg Sum.inr (Subtype.ext (P.uniq i h'))

theorem uniqueName : Function.Injective (fun p : (i : L.I) × Vertex (L.switch i) => code P p.1 p.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change code P i x = code P j y at h
  cases code_key P h
  rw [code_unique P i h]

#print axioms uniqueName
end FCRawSwitch
