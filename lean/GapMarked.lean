import GapPlaces
namespace Gap.Mark
open Machines
variable {A : Type} (m : Mark A)

-- Insert none immediately before the marked symbol; a trailing none marks the terminal.
abbrev Stage := Option (m.S × Bool)

def read : m.Stage → Option A → m.Stage
  | none, _ => none
  | some (p,b), some x => some (m.d.step p x,b)
  | some (p,false), none => some (m.mark p,true)
  | some (_,true), none => none

def book : DFA (Option A) :=
  ⟨m.Stage,optionTable (prod m.d.tab boolTable),some (m.d.init,false),m.read,
    fun s => s.elim false (fun t => t.2 && m.d.out t.1)⟩

theorem noMarker (u : List A) (p : m.S) (b : Bool) :
    (u.map some).foldl m.read (some (p,b)) = some (u.foldl m.d.step p,b) := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih => simp only [List.map_cons,List.foldl_cons,read]; exact ih _

theorem split (w : List (Option A)) :
    (∃ s : List A, w = s.map some) ∨ (∃ (u : List A) (z : List (Option A)), w = u.map some ++ none :: z) := by
  induction w with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons x w ih =>
    cases x with
    | none => exact Or.inr ⟨[],w,rfl⟩
    | some a =>
      rcases ih with ⟨s,rfl⟩ | ⟨u,z,rfl⟩
      · exact Or.inl ⟨a::s,rfl⟩
      · exact Or.inr ⟨a::u,z,by simp⟩

theorem dead (w : List (Option A)) : w.foldl m.read none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem book_ok (w : List (Option A)) :
    acc m.book w ↔ ∃ u s : List A, w = u.map some ++ none :: s.map some ∧
      m.valid (u.foldl m.d.step m.d.init) s = true := by
  change m.book.out (w.foldl m.read (some (m.d.init,false))) = true ↔ _
  constructor
  · intro h
    rcases split w with ⟨s,rfl⟩ | ⟨u,z,rfl⟩
    · rw [noMarker] at h
      contradiction
    rw [List.foldl_append,noMarker,List.foldl_cons] at h
    change m.book.out (z.foldl m.read (some (m.mark (u.foldl m.d.step m.d.init),true))) = true at h
    rcases split z with ⟨s,rfl⟩ | ⟨t,r,rfl⟩
    · rw [noMarker] at h
      exact ⟨u,s,rfl,h⟩
    · rw [List.foldl_append,noMarker,List.foldl_cons] at h
      change m.book.out (r.foldl m.read none) = true at h
      rw [dead] at h
      contradiction
  · rintro ⟨u,s,rfl,h⟩
    rw [List.foldl_append,noMarker,List.foldl_cons]
    change m.book.out ((s.map some).foldl m.read (some (m.mark (u.foldl m.d.step m.d.init),true))) = true
    rw [noMarker]; exact h

theorem markedGraph (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (w : List (Option A)) :
    acc (graphMark a (within v e)).book w ↔ ∃ u s t,
      w = u.map some ++ none :: s.map some ∧ s.head? ≠ t.head? ∧
      acc v (u++s) ∧ acc v (u++t) ∧ acc e (zipPad (u++s) (u++t)) := by
  rw [book_ok]
  constructor
  · rintro ⟨u,s,eq,h⟩
    obtain ⟨t,he,ne⟩ := (graphMark_ok a (within v e) u s).mp h
    exact ⟨u,s,t,eq,ne,(within_zip _ _ _ _).mp he⟩
  · rintro ⟨u,s,t,eq,ne,he⟩
    exact ⟨u,s,eq,(graphMark_ok a (within v e) u s).mpr ⟨t,(within_zip _ _ _ _).mpr he,ne⟩⟩

end Gap.Mark
