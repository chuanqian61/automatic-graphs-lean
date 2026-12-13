import WideLocal
import WidePrimitive

namespace FixedLocal.Presentation
open Machines PortsRC PortsTrace ForestWalk
variable (P : FixedLocal.Presentation)

def commonPR :=
  letI := PrimDFA.primTable P.a
  ∃ c : List P.A → Fin 2, Primrec c ∧ ∀ u v, P.adj u v → c u ≠ c v

def singleTarget (d : DFA P.A) :=
  ∀ u v w, acc d u → acc d v → acc d w → line P.s P.r u v → line P.s P.r u w → v=w

def slice (b : ℕ) := arc (P.part b) P.s P.r
theorem slice_sub (b : ℕ) (x y : List P.A) (h : P.slice b x y) : P.adj x y :=
  ⟨((both ..).mp h.1).1,((both ..).mp h.2.1).1,h.2.2⟩
theorem restrictedPR (hp : P.commonPR) :
    letI := PrimDFA.primTable P.a
    ∃ c : List P.A → Fin 2, Primrec c ∧ (∀ u v, P.adj u v → c u ≠ c v) ∧
      ∀ b u v, P.slice b u v → c u ≠ c v := by
  letI := PrimDFA.primTable P.a
  obtain ⟨c,h,he⟩ := hp
  exact ⟨c,h,he,fun b u v hu => he _ _ (P.slice_sub b u v hu)⟩

theorem functional (h : P.valid) :
    P.singleTarget P.full ∧ ∀ b, P.singleTarget (P.part b) := by
  exact ⟨fun _ _ _ _ hv hw => P.functional_on_full h.2.1 hv hw,
    fun _ _ _ _ _ hv hw => P.functional_on_full h.2.1 ((both ..).mp hv).1 ((both ..).mp hw).1⟩

theorem dichotomy (h : P.valid) (b : ℕ) :
    (A07Standard.halts b → P.Two b) ∧ (¬ A07Standard.halts b → ¬ P.RC b) :=
  ⟨fun hh => h.2.2.2.1 b ((h.2.2.1 b).mpr hh),mt ((h.2.2.1 b).mp)⟩

end FixedLocal.Presentation

namespace FixedSource
open Machines A07Standard PortsRC PortsTrace FixedLocal
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))
variable (q : Table (FoldedTape.State Q)) (g : Table (FoldedTape.Cell TapeAlphabet))
variable [DecidableEq (Pair Q)]

theorem pr_local : (present S a q g).commonPR := by
  let P := present S a q g
  letI := PrimDFA.primTable P.a
  obtain ⟨c,hc,h⟩ := primLift S a P.a P.s
  refine ⟨c,hc,?_⟩
  intro x y e
  have hs := base_sub (all_sub a (combined S (suffix S a q g))) (arc_image e)
  rw [underlying] at hs
  exact h x y hs

theorem fixed_ports_PR :
    ∃ P : Presentation, P.valid ∧ P.commonPR ∧ P.singleTarget P.full ∧
      ∀ b, P.singleTarget (P.part b) := by
  classical
  obtain ⟨Q,fQ,S,h⟩ := calibrated
  letI := fQ
  letI : Fintype (FoldedTape.Cell TapeAlphabet) :=
    Fintype.ofInjective (fun c => (c.pos,c.neg,c.origin))
      (by intro x y; cases x;cases y; simp)
  let a := alphabet (Q:=Q)
  let q := witnessTable (FoldedTape.State Q)
  let g := witnessTable (FoldedTape.Cell TapeAlphabet)
  letI := a.eq
  have hp := valid_presentation S a q g h
  exact ⟨present S a q g,hp,pr_local S a q g,(present S a q g).functional hp⟩

#print axioms FixedLocal.Presentation.restrictedPR
#print axioms FixedLocal.Presentation.dichotomy
#print axioms fixed_ports_PR
end FixedSource
