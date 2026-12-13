import WideScanner
import WideNegative
import WideGeometry

/-! An actual two-local, fixed-alphabet, fixed-port presentation: all
dependence on b passes through the factor Ωα^bβ. The symbols of the
underlying tape language and its finite state annotations are fixed. -/
namespace FixedLocal
open Machines A07Standard PortsRC PortsTrace ForestWalk

structure Presentation where
  A : Type
  B : Type
  a : Table A
  b : Table B
  loc : LocalRule A
  s : A → B
  r : A → B
  o : A
  x : A
  y : A

namespace Presentation
variable (P : Presentation)

def full := machine P.a P.loc
def part (k : ℕ) := byFactor P.a P.loc P.o P.x P.y k
def adj := arc P.full P.s P.r
def RC (k : ℕ) := regularColor (P.part k) (arcs P.b P.s P.r)
def Two (k : ℕ) := ∃ c d, cover (P.part k) (line P.s P.r) [c,d]
def goodGeometry := faithful P.full P.s ∧ TreeLike P.adj ∧
  (∀ n, diameterAtMost P.adj n (2*n.log2)) ∧
  (∀ u v, P.adj u v → u.length=v.length) ∧
  ∀ u, ∃ l : List (List P.A), ∀ (p : ℕ → List P.A) k, Path P.adj p k → p 0=u → p k ∈ l

theorem full_spec (u : List P.A) : acc P.full u ↔ localWord P.loc u := machine_spec ..
theorem part_spec (k : ℕ) (u : List P.A) : acc (P.part k) u ↔
    localWord P.loc u ∧ ∃ l m, u=l++(P.o::(List.replicate k P.x++[P.y]))++m := byFactor_spec ..

theorem length_preserving (u v : List P.A) (h : P.adj u v) : u.length=v.length := by
  rcases h.2.2 with h|h
  · simpa using congrArg List.length h
  · simpa using congrArg List.length h.symm

theorem functional_on_full (hp : P.goodGeometry) {u v w : List P.A}
    (hv : acc P.full v) (hw : acc P.full w) (h : line P.s P.r u v) (k : line P.s P.r u w) :
    v=w := line_functional hp.1 hv hw h k

def complete := REPred P.RC ∧ ∀ p : ℕ → Prop, REPred p → Reduces p P.RC

theorem complete_of (h : ∀ b, P.RC b ↔ A07Standard.halts b) : P.complete := by
  refine ⟨halts_re.of_eq (fun n => (h n).symm),?_⟩
  intro p hp
  obtain ⟨f,hf,hf'⟩ := fixedInput_manyOne hp
  exact ⟨f,hf,fun n => (hf' n).trans (h _).symm⟩

def valid := (P.o≠P.x ∧ P.o≠P.y ∧ P.x≠P.y) ∧ P.goodGeometry ∧
    (∀ b, P.RC b ↔ A07Standard.halts b) ∧ (∀ b, P.RC b → P.Two b) ∧ P.complete

end Presentation
end FixedLocal

namespace FixedSource
open Machines A07Standard PortsRC PortsTrace ForestWalk FixedLocal
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))
variable (q : Table (FoldedTape.State Q)) (g : Table (FoldedTape.Cell TapeAlphabet))
variable [DecidableEq (Pair Q)]

def present : Presentation :=
  let d := combined S (suffix S a q g)
  ⟨Mark d, Sym Q,PortsTrace.alphabet (prod a a) d,a,rule d,src d,dst d,
    (.inl 4,(letters S).omega),(.inl 5,(letters S).alpha),(.inl 5,(letters S).beta)⟩

theorem directed :
    FixedBlocks.sameLengthEdge (combined S (suffix S a q g)) = allRaw S := by
  funext x y
  exact propext (all_edges ..)

theorem underlying : PortsTrace.raw (combined S (suffix S a q g)) = allAdj S := by
  unfold PortsTrace.raw allAdj
  rw [directed]

theorem geometry : (present S a q g).goodGeometry := by
  let d := combined S (suffix S a q g)
  have hf : ∀ x y z, FixedBlocks.sameLengthEdge d x y → FixedBlocks.sameLengthEdge d x z → y=z := by
    rw [directed S a q g]
    exact allFunctional
  have ht : TreeLike (PortsTrace.raw d) := (underlying S a q g).symm ▸ allTree S a
  have hd : ∀ n, diameterAtMost (PortsTrace.raw d) n (2*n.log2) := by
    rw [underlying S a q g]
    exact allDiameter S a
  obtain ⟨h1,h2,h3⟩ := preserve (all_sub a d) hf ht (fun n => 2*n.log2) hd
  exact ⟨h1,h2,h3,(present S a q g).length_preserving,finiteLayer a d _⟩

theorem shade_local (u v : List (present S a q g).A) (h : (present S a q g).adj u v) :
    shade S a (u.map (present S a q g).s) ≠ shade S a (v.map (present S a q g).s) := by
  have hs := base_sub (all_sub a (combined S (suffix S a q g))) (arc_image h)
  rw [underlying] at hs
  exact allColor S a _ _ hs

theorem classify (b : ℕ) :
    (present S a q g).RC b ↔ ∃ n, Frames.run (Tape.next (tape S)) (seed S b) n=none :=
  (regular_iff S a q g b).trans (wide_iff S a q g b)

theorem two (b : ℕ) (h : (present S a q g).RC b) : (present S a q g).Two b := by
  obtain ⟨p,hp⟩ := wide_positive S a q g b _ (endTest_weak S a) ((classify S a q g b).mp h)
  let P := present S a q g
  have he : port (P.part b) P.s P.r = WideRaw S b := by
    funext x y;exact propext (exact_ports S a q g b x y)
  rw [←he] at hp
  exact ⟨_,_,pull_colors _ _ _ _ hp⟩

theorem valid_presentation (h : ∀ b, (∃ n, Frames.run (Tape.next (tape S)) (seed S b) n=none) ↔ A07Standard.halts b) :
    (present S a q g).valid := by
  have hr := fun b => (classify S a q g b).trans (h b)
  exact ⟨distinct S (suffix S a q g),geometry S a q g,hr,two S a q g,
    (present S a q g).complete_of hr⟩

theorem fixed_ports :
    ∃ P : Presentation, P.valid ∧
      ∃ c : List P.A → Fin 2, ∀ u v, P.adj u v → c u ≠ c v := by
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
  exact ⟨present S a q g,valid_presentation S a q g h,_,shade_local S a q g⟩

#print axioms classify
#print axioms two
#print axioms geometry
#print axioms fixed_ports
end FixedSource
