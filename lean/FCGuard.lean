import FCSegments
import PrimLiteral
import PrimDFA
import FCRealSource

namespace FCGuard
open PrimDFA PrimLiteral Machines FCSegments
variable {A : Type} (f : A → Option ℕ)
abbrev St := Bool × ℕ
abbrev Word := List ℕ

def step (w : Word) (s : St) (a : Option A) : St :=
  bif a.isNone then (s.1 && (s.2 == w.length),0)
  else bif (a.bind f).isSome then (s.1,edge w s.2 ((a.bind f).getD 0)) else s

def states (w : Word) : List St :=
  (List.range (w.length+2)).flatMap (fun i => [(false,i),(true,i)])

theorem mem (s : St) (w : Word) : s ∈ states w ↔ s.2 ≤ w.length+1 := by
  obtain ⟨b,i⟩ := s
  cases b <;> simp [states] <;> omega

def guard : Family Word (Option A) St where
  states := states
  start _ := (true,0)
  step := step f
  out _ := Prod.fst
  start_mem w := (mem _ w).mpr (Nat.zero_le _)
  step_mem := by
    intro w s h a
    rw [mem] at h ⊢
    unfold step
    cases a.isNone <;> cases (a.bind f).isSome <;> first
      | exact Nat.zero_le _
      | exact edge_bound _ _ _
      | exact h

instance guardPR [Primcodable A] [Finite (Option A)] : FirstOrder (guard f) where
  states := by
    have hr : Primrec (fun w : Word => List.range (w.length+2)) :=
      Primrec.list_range.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.list_length))
    exact Primrec.list_flatMap hr (Primrec.list_cons.comp ((Primrec.const false).pair Primrec.snd)
      (Primrec.list_cons.comp ((Primrec.const true).pair Primrec.snd) (Primrec.const []))).to₂
  start := Primrec.const _
  out := (Primrec.fst.comp Primrec.snd).to₂
  step := by
    have g : Primrec (fun a : Option A => (a.bind f).isSome) := Primrec.dom_fintype _
    have v : Primrec (fun a : Option A => (a.bind f).getD 0) := Primrec.dom_fintype _
    have h : Primrec (fun a : Option A => a.isNone) := Primrec.dom_fintype _
    have p : Primrec (fun x : (Word × St) × Option A => x.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have q : Primrec (fun x : (Word × St) × Option A => x.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have w : Primrec (fun x : (Word × St) × Option A => x.1.1) :=
      Primrec.fst.comp Primrec.fst
    exact Primrec.cond (h.comp Primrec.snd)
      (((Primrec.dom_bool₂ (· && ·)).comp p
        (Primrec.beq.comp q (Primrec.list_length.comp w))).pair (Primrec.const 0))
      (Primrec.cond (g.comp Primrec.snd)
        (p.pair (edge_prim.comp (w.pair (q.pair (v.comp Primrec.snd)))))
        (Primrec.snd.comp Primrec.fst))

theorem slot (w : Word) (b : Bool) (x : List A) (q : ℕ) :
    (x.map some).foldl (step f w) (b,q) = (b,(x.filterMap f).foldl (edge w) q) := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih =>
    cases ha : f a <;> simp [ha,ih,step]

theorem endSlot (w : Word) (x : Word) :
    x.foldl (edge w) 0 = w.length ↔ x = w := by
  have aux (u : Word) (q : ℕ) :
      u.foldl (edge w) q = w.length ↔ q ≤ w.length ∧ u = w.drop q := by
    induction u generalizing q with
    | nil =>
      simp only [List.foldl_nil]
      constructor
      · rintro rfl; simp
      · rintro ⟨h,e⟩
        have := congrArg List.length e; simp at this
        omega
    | cons z u ih =>
      rw [List.foldl_cons,ih]
      by_cases h : w[q]? = some z
      · have hq := (List.getElem?_eq_some_iff.mp h).1
        have hh : w.drop q = z :: w.drop (q+1) := by
          rw [List.drop_eq_getElem_cons hq,(List.getElem?_eq_some_iff.mp h).2]
        simp [edge,h,hh,show q+1 ≤ w.length by omega,show q ≤ w.length by omega]
      · have hn : z::u ≠ w.drop q := by
          intro h'
          exact h (by simpa [List.head?_drop] using (congrArg List.head? h').symm)
        simp [edge,h,hn]
  simpa using aux x 0

theorem exactGuard (w : Word) (xs : List (List A)) :
    acc (castFamily (guard f) w) (encode xs) ↔ ∀ x ∈ xs, x.filterMap f = w := by
  have aux (b : Bool) :
      ((encode xs).foldl (step f w) (b,0)).1 = true ↔ b = true ∧ ∀ x ∈ xs, x.filterMap f = w := by
    induction xs generalizing b with
    | nil => simp [encode]
    | cons x xs ih =>
      change (((x.map some ++ [none]) ++ encode xs).foldl (step f w) (b,0)).1 = true ↔ _
      rw [List.foldl_append,List.foldl_append,slot]
      change ((encode xs).foldl (step f w) (b && ((x.filterMap f).foldl (edge w) 0 == w.length),0)).1 = true ↔ _
      rw [ih]
      simp [endSlot,and_assoc]
  rw [cast_correct]
  exact (aux true).trans (by simp)

open A07Standard

def code (g : Table TapeAlphabet) (e : ℕ) :=
   ((numericInput e).tail.map FCStage.decode).map (alphabetIndex g)

theorem code_prim (g : Table TapeAlphabet) : Primrec (code g) := by
  let a := fun t => alphabetIndex g (FCStage.decode t)
  have h : Primrec (fun t : ℕ => if t = 0 then a 0 else if t = 1 then a 1 else a 2) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const _) (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1))
      (Primrec.const _) (Primrec.const _))
  have ht := Primrec.list_tail.comp numericInput_prim
  apply (Primrec.list_map ht (h.comp Primrec.snd).to₂).of_eq
  intro e
  simp only [code,List.map_map]
  apply List.map_inj_left.mpr
  intro t hmem
  have hlt := numericInput_tags e t (List.mem_of_mem_tail hmem)
  dsimp only [Function.comp_def]
  have : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

end FCGuard
#print axioms FCGuard.guardPR
#print axioms FCGuard.code_prim
#print axioms FCGuard.exactGuard
