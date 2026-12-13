import JLiteralGraph
import PrimCat
namespace JRealized
open Machines PrimDFA PrimWire PrimBC73 RawScanners RawAssembly FixedBlocks
open A07Standard FixedSource RawDegree JReduction WireInput WireC2
variable {A Q : Type}
set_option maxHeartbeats 1000000

theorem catR (a : Table A) {d e : Nat → DFA A}
    (hd : Realized a d) (he : Realized a e) : Realized a (fun n => cat (d n) (e n)) := by
  obtain ⟨f,hf,fd⟩ := hd
  obtain ⟨g,hg,ge⟩ := he
  letI : Primcodable A := primTable a
  letI : FirstOrder (idx a f) := idx_prim _ hf
  letI : FirstOrder (idx a g) := idx_prim _ hg
  refine ⟨_,wire_prim (catF (idx a f) (idx a g)) a,?_⟩
  intro n w
  refine (wire_correct _ _ _ _).trans ((sim_correct _ _ _ (catSim _ _ _ _ n
    (idxSim a f n) (idxSim a g n)) w).trans ?_)
  simp only [cat_ok,letterDFA,fd,ge]

variable (S : FoldedTape.Source Q TapeAlphabet)

theorem ends (a : Table (FixedSource.Sym Q)) (tick : Bool) :
    Realized (prod a a) (fun b => RawEnds.scanner a (seed S b) tick) := by
  unfold RawEnds.scanner
  exact catR _ (literal S a tick) (fixedR _ _)

theorem directed (a : Table (FixedSource.Sym Q)) (j : RawGrammar.M (FoldedTape.State Q) (FoldedTape.Cell TapeAlphabet)) :
    Realized (prod a a) (fun b => RawGrammar.direct (RawEnds.initial a (seed S b)) j
      (RawEnds.ending a (seed S b))) := by
  exact catR _ (fixedR _ _) (catR _ (ends S a false)
    (catR _ (fixedR _ _) (catR _ (ends S a true) (fixedR _ _))))

theorem linear_source (q : Table (FoldedTape.State Q))
    (g : Table (FoldedTape.Cell TapeAlphabet)) :
    strong (fun b => ∃ n, Frames.run (Tape.next (FoldedTape.folded S)) (seed S b) n=none) := by
  let a := RawClock.alphabet q g
  obtain ⟨f,hf,he⟩ := toBinary a (V q g) (directed S a (JCompiler.scanner q g (FoldedTape.folded S)))
  exact transfer q g _ (seed S) f hf he

theorem linear_hard : strong halts := by
  obtain ⟨Q,hQ,S,hs⟩ := calibrated
  letI := hQ
  let q := fixedState (witnessTable Q)
  let g := NativeInput.finiteCell (witnessTable TapeAlphabet)
  exact (funext (fun b => propext (hs b))) ▸ linear_source S q g

#print axioms catR
#print axioms linear_hard
end JRealized
