import FixedBlocks

namespace RawStack
open Machines
variable {A : Type}
abbrev Track (A : Type) := List (Option A × Option A)
abbrev Q (A : Type) := Option (Option (Option A))
def dead : Q A := none
def pad : Q A := some none
def eqs : Q A := some (some none)
def live (g : A) : Q A := some (some (some g))

def dlt [DecidableEq A] : Q A → (Option A × Option A) → Q A
 | none, _ => dead
 | some none, (x,y) => if x=none ∧ y=none then pad else dead
 | some (some none), (x,y) => if x=y then if x=none then pad else eqs else dead
 | some (some (some g)), (x,y) => if y=some g then some (x.map some) else dead

def fin : Q A → Bool
 | some none | some (some none) => true
 | _ => false

def scanner (a : Table A) (q : Q A) : DFA (Option A × Option A) := by
  letI := a.eq
  exact ⟨_,FixedBlocks.optional (FixedBlocks.optional (FixedBlocks.optional a)),q,dlt,fin⟩
def push (a : Table A) (g : A) := scanner a (live g)
def same (a : Table A) := scanner a eqs

def col (n : Nat) (l : List A) := (List.range n).map fun i => l[i]?
@[simp] theorem col_nil (n : Nat) : col n ([] : List A) = List.replicate n none := by
  simp [col,List.map_const']
@[simp] theorem col_cons (n : Nat) (g : A) (l : List A) :
    col (n+1) (g::l) = some g :: col n l := by
  simp [col,List.range_succ_eq_map,Function.comp_def]

section
variable [DecidableEq A]
def ok (q : Q A) (w : Track A) := fin (w.foldl dlt q) = true
theorem read (q : Q A) (x y : Option A) (w : Track A) :
    ok q ((x,y)::w) ↔ ok (dlt q (x,y)) w := Iff.rfl

@[simp] theorem no (w : Track A) : ¬ok dead w := by
  induction w with
  | nil => exact Bool.noConfusion
  | cons _ _ ih => exact ih

theorem padding (w : Track A) : ok pad w ↔
    w.map Prod.fst = List.replicate w.length none ∧ w.map Prod.snd = List.replicate w.length none := by
  induction w with
  | nil => exact iff_of_true rfl ⟨rfl,rfl⟩
  | cons p w ih =>
    obtain ⟨x,y⟩ := p
    rw [read]
    change ok (if x=none ∧ y=none then pad else dead) _ ↔ _
    cases x <;> cases y <;> simp [ih,List.replicate_succ]

theorem pushed (g : A) (w : Track A) :
    ok (live g) w ↔ ∃ l : List A, l.length < w.length ∧
      w.map Prod.fst = col w.length l ∧ w.map Prod.snd = col w.length (g::l) := by
  induction w generalizing g with
  | nil => simp [ok,live,fin]
  | cons p w ih =>
    obtain ⟨x,y⟩ := p
    rw [read]
    change ok (if y=some g then some (x.map some) else dead) _ ↔ _
    constructor
    · intro h
      split at h
      · rename_i e; subst y
        cases x with
        | none =>
          obtain ⟨hu,hv⟩ := (padding w).mp h
          exact ⟨[],by simp [hu,hv,List.replicate_succ]⟩
        | some z =>
          obtain ⟨l,hl,hu,hv⟩ := (ih z).mp h
          exact ⟨z::l,by simp [hl,hu,hv]⟩
      · exact (no _ h).elim
    · rintro ⟨l,hl,hu,hv⟩
      simp only [List.map_cons,List.length_cons,col_cons,List.cons.injEq] at hv
      rw [if_pos hv.1]
      cases l with
      | nil =>
        simp only [List.map_cons,List.length_cons,col_nil,List.replicate_succ,List.cons.injEq] at hu
        rw [hu.1]
        exact (padding w).mpr ⟨hu.2,by simpa using hv.2⟩
      | cons z l =>
        simp only [List.map_cons,List.length_cons,col_cons,List.cons.injEq] at hu
        rw [hu.1]
        exact (ih z).mpr ⟨l,by simpa using hl,hu.2,hv.2⟩

theorem unchanged (w : Track A) :
    ok eqs w ↔ ∃ l : List A, l.length ≤ w.length ∧
      w.map Prod.fst = col w.length l ∧ w.map Prod.snd = col w.length l := by
  induction w with
  | nil => exact iff_of_true rfl ⟨[],Nat.le_refl _,rfl,rfl⟩
  | cons p w ih =>
    obtain ⟨x,y⟩ := p
    rw [read]
    change ok (if x=y then if x=none then pad else eqs else dead) _ ↔ _
    constructor
    · intro h
      split at h
      · rename_i e;subst y
        cases x with
        | none =>
          rw [if_pos rfl] at h
          obtain ⟨hu,hv⟩ := (padding w).mp h
          exact ⟨[],by simp [hu,hv,List.replicate_succ]⟩
        | some z =>
          rw [if_neg (by simp)] at h
          obtain ⟨l,hl,hu,hv⟩ := ih.mp h
          exact ⟨z::l,by simp [hl,hu,hv]⟩
      · exact (no _ h).elim
    · rintro ⟨l,hl,hu,hv⟩
      cases l with
      | nil =>
        simp only [List.map_cons,List.length_cons,col_nil,List.replicate_succ,List.cons.injEq] at hu hv
        rw [hu.1,hv.1,if_pos rfl,if_pos rfl]
        exact (padding w).mpr ⟨hu.2,hv.2⟩
      | cons z l =>
        simp only [List.map_cons,List.length_cons,col_cons,List.cons.injEq] at hu hv
        rw [hu.1,hv.1,if_pos rfl,if_neg (by simp)]
        exact ih.mpr ⟨l,by simpa using hl,hu.2,hv.2⟩
end

theorem push_ok (a : Table A) (g : A) (w : Track A) :
    acc (push a g) w ↔ ∃ l : List A, l.length < w.length ∧
      w.map Prod.fst=(List.range w.length).map (fun i => l[i]?) ∧
      w.map Prod.snd=(List.range w.length).map (fun i => (g::l)[i]?) := by
  letI := a.eq
  exact pushed _ _

theorem same_ok (a : Table A) (w : Track A) :
    acc (same a) w ↔ ∃ l : List A, l.length ≤ w.length ∧
      w.map Prod.fst=(List.range w.length).map (fun i => l[i]?) ∧
      w.map Prod.snd=(List.range w.length).map (fun i => l[i]?) := by
  letI := a.eq
  exact unchanged _

#print axioms push_ok
#print axioms same_ok
end RawStack
