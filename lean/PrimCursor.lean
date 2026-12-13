import PrimBC73
import C2Filter
namespace PrimCursor
open Machines PrimDFA C2Filter RawPositive

variable {P A S : Type}

def liftF (f : Family P A S) : Family P (Letter A) (Bool × S) where
  states := fun p => (f.states p).flatMap fun s => [(false,s),(true,s)]
  start := fun p => (false,f.start p)
  step := fun p => cursorStep (f.step p)
  out := fun p s => f.out p s.2
  start_mem := fun p => List.mem_flatMap.mpr ⟨_,f.start_mem p,by simp⟩
  step_mem := by
    intro p z hz a
    have hz' : z.2 ∈ f.states p := by
      obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hz
      simp at he
      rcases he with rfl | rfl <;> exact hx
    have hfold (xs : List A) (s : S) (hs : s ∈ f.states p) :
        xs.foldl (f.step p) s ∈ f.states p := by
      induction xs generalizing s with
      | nil => exact hs
      | cons a l ih => exact ih _ (f.step_mem p s hs a)
    unfold cursorStep
    split
    · exact hz
    · exact List.mem_flatMap.mpr ⟨_,hfold (fields a) _ hz',by cases isStop a <;> simp⟩

def liftSim (f : Family P A S) (d : P → DFA A) (p : P) (h : Simulates f d p) :
    Simulates (liftF f) (fun z => cursor (d z)) p where
  relate := fun x y => x.1 = y.1 ∧ h.relate x.2 y.2
  init := ⟨rfl,h.init⟩
  out := fun x y r => h.out _ _ r.2
  step := by
    rintro ⟨i,x⟩ ⟨j,y⟩ a ⟨hij,hxy⟩
    change i=j at hij
    change (cursorStep (f.step p) (i,x) a).1 = (cursorStep (d p).step (j,y) a).1 ∧
      h.relate (cursorStep (f.step p) (i,x) a).2 (cursorStep (d p).step (j,y) a).2
    subst j
    cases i
    · refine ⟨rfl,?_⟩
      change h.relate ((fields a).foldl (f.step p) x) ((fields a).foldl (d p).step y)
      generalize fields a = xs
      induction xs generalizing x y with
      | nil => exact hxy
      | cons b l ih => exact ih _ _ (h.step _ _ b hxy)
    · exact ⟨rfl,hxy⟩

theorem lift_prim [Primcodable P] [Primcodable A] [Primcodable S] [Primcodable (Letter A)]
    (f : Family P A S) [h : FirstOrder f] (v : Table (Letter A)) :
    FirstOrder (liftF f) := by
  letI := finiteTable v
  have pair : Primrec (fun s : S => [(false,s),(true,s)]) :=
    Primrec.list_cons.comp ((Primrec.const false).pair Primrec.id)
      (Primrec.list_cons.comp ((Primrec.const true).pair Primrec.id) (Primrec.const []))
  refine ⟨Primrec.list_flatMap h.states (pair.comp Primrec.snd).to₂,
    (Primrec.const false).pair h.start,?_,(h.out.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂⟩
  let X := (P × Bool × S) × Letter A
  have hp : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hz : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hrun : Primrec (fun x : X => (fields x.2).foldl (f.step x.1.1) x.1.2.2) :=
    Primrec.list_foldl ((Primrec.dom_fintype fields).comp Primrec.snd) (Primrec.snd.comp hz)
      (h.step.comp (((hp.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hz) (Primrec.const true)) hz
    (((Primrec.dom_fintype isStop).comp Primrec.snd).pair hrun)
#print axioms lift_prim
end PrimCursor
