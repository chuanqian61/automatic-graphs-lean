import JReduction
import RawMerge
import MergerGeometry

namespace JMergerReduction
set_option maxHeartbeats 1500000
open RawGrammar RawDegree Machines RevTape FixedBlocks
variable {Q G : Type}

def comp (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :=
  let a := RawClock.alphabet q g
  RawMerge.graph a (RawEnds.initial a s) (JCompiler.scanner q g m) (RawEnds.ending a s)

def E (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :=
  binaryE (RawClock.alphabet q g) (comp q g m s)

theorem raw_eq (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    sameLengthEdge (comp q g m s) = (fun x y => mergerRaw m s x y ∨ mergerRaw m s y x) := by
  let a := RawClock.alphabet q g
  funext x y
  exact propext (RawMerge.graph_ok a (RawEnds.init_ok a s) (JCompiler.scanner_ok q g m)
    (RawEnds.final_ok a s) x y)

theorem positive (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (h : ∃ n, Frames.run (Tape.next m) s n=none) : RegularFamily (JReduction.V q g) (E q g m s) 2 := by
  let a := RawClock.alphabet q g
  obtain ⟨t,ht⟩ := ((Frames.halting Tape.width s (Tape.next m)).symm.trans
    (Frames.bcl Tape.width s _ (Frames.functional (Tape.next m)))).mp h
  have hc := (RevTests.positive a (RawEnds.init_ok a s) (JCompiler.scanner_ok q g m)
    (RawEnds.final_ok a s) t ht).2
  rw [←raw_eq q g m s] at hc
  exact (binary_regular_family a (universal _) (comp q g m s) 2).mpr (JReduction.toFamily hc)

theorem binary_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    (∃ k, RegularFamily (JReduction.V q g) (E q g m s) k) ↔
      ∃ n, Frames.run (Tape.next m) s n=none := by
  let a := RawClock.alphabet q g
  constructor
  · rintro ⟨k,hk⟩
    have hh := JReduction.fromFamily ((binary_regular_family a (universal _) (comp q g m s) k).mp hk)
    rw [raw_eq] at hh
    exact (RevTests.restricted_iff a (RawEnds.init_ok a s) (JCompiler.scanner_ok q g m)
      (RawEnds.final_ok a s)).2.mp hh
  · exact fun h => ⟨2,positive q g m s h⟩

def paint (q : Table Q) (g : Table G) (s : Tape.Config Q G) (x : Text Q G) : Fin 2 :=
  let _ := q.eq
  let _ := g.eq
  ⟨(trailing s (parse x).data).log2 % 2,Nat.mod_lt _ (by decide)⟩

theorem actual_paint (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G)
    {x y : Text Q G} (h : mergerRaw m s x y) : paint q g s x ≠ paint q g s y := by
  let _ := q.eq
  let _ := g.eq
  have hh := merger_grade m s x y h
  intro he
  have eq := congrArg Fin.val he
  change (trailing s (parse x).data).log2 % 2 = (trailing s (parse y).data).log2 % 2 at eq
  omega

theorem binTwo (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    ∀ x y, acc (JReduction.V q g) x → acc (JReduction.V q g) y → sameLengthEdge (E q g m s) x y →
    transportColor (RawClock.alphabet q g) (paint q g s) 0 x ≠
    transportColor (RawClock.alphabet q g) (paint q g s) 0 y := by
  apply transportColor_correct (RawClock.alphabet q g) (universal _) (comp q g m s) (paint q g s) 0
  intro x y _ _ he
  rw [raw_eq] at he
  exact he.elim (actual_paint q g m s) (fun h => (actual_paint q g m s h).symm)

#print axioms raw_eq
#print axioms binary_iff
#print axioms binTwo
end JMergerReduction
