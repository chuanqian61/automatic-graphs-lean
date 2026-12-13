import PrimBC73
import WireInput

namespace WirePromise
open Machines FixedBlocks PrimDFA PrimBC73 BC73Raw SeededReductions

def simple (v : DFA Bool) (e : DFA (PadPair Bool)) :=
  (∀ x, acc v x → ¬acc e (zipPad x x)) ∧
  ∀ x y, acc v x → acc v y → acc e (zipPad x y) →
    x.length=y.length ∧ acc e (zipPad y x)

def promised (n : Nat) : Prop :=
  ∃ p, NatCodec.interpretGraph n = some p ∧
    simple (SerializedReductions.vertex p) (SerializedReductions.edge p)

theorem simple_from (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (i : DFA (TapePatterns.Symbol Q G)) :
    simple (cliqueVertexFrom q g i) (cliqueEdgeFrom q g m i) := by
  constructor
  · intro x hx h
    obtain ⟨y,_,rfl⟩ := (binary_vertex_image ..).mp hx
    exact raw_no_loop _ _ _ _ ((compiled_same_length_edge ..).mp ((NoPadding.padded_accept ..).mp h))
  · intro x y hx hy h
    refine ⟨((NoPadding.padded_accept ..).mp h).1, ?_⟩
    obtain ⟨u,_,rfl⟩ := (binary_vertex_image ..).mp hx
    obtain ⟨v,_,rfl⟩ := (binary_vertex_image ..).mp hy
    apply (NoPadding.padded_accept ..).mpr
    apply (compiled_same_length_edge ..).mpr
    exact raw_symmetric _ _ _ _ _ ((compiled_same_length_edge ..).mp ((NoPadding.padded_accept ..).mp h))

theorem simple_agree (v v' : DFA Bool) (e e' : DFA (PadPair Bool))
    (hv : ∀ w, acc v w ↔ acc v' w) (he : ∀ w, acc e w ↔ acc e' w) :
    simple v e ↔ simple v' e' := by
  unfold simple
  simp only [hv,he]

set_option maxHeartbeats 1000000

theorem numeric_promised (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (w : List Nat) :
    let a := TapePatterns.symbolAlphabet q g
    promised (numeric a (letterAlphabet a) (TapePatterns.configDFA q g) (TapePatterns.stepDFA q g m) w) := by
  classical
  let a := TapePatterns.symbolAlphabet q g
  let v := letterAlphabet a
  let c := TapePatterns.configDFA q g
  let r := TapePatterns.stepDFA q g m
  let p := literalInput a w
  let n := numeric a v c r w
  change promised n
  let graph : SerializedReductions.GraphImage :=
    ⟨PrimWire.asImage (asWire (vertexFam a v c) Machines.boolTable p),
      PrimWire.asImage (asWire (edgeFam a v c r) SerializedReductions.binaryPairs p)⟩
  have hn : n = NatCodec.graphNumber graph := by
    exact PrimSerialize.encodeGraph_exact _ _
  have hv (u) : acc (SerializedReductions.vertex graph) u ↔
      acc (cliqueVertexFrom q g (letterDFA a p)) u :=
    (wire_correct _ Machines.boolTable p u).trans (sim_correct _ _ _ (vertexF_sim a v c p) u)
  have he (u) : acc (SerializedReductions.edge graph) u ↔
      acc (cliqueEdgeFrom q g m (letterDFA a p)) u :=
    (wire_correct _ SerializedReductions.binaryPairs p u).trans (sim_correct _ _ _ (edgeF_sim a v c r p) u)
  rw [hn]
  exact ⟨graph,NatCodec.graph_index_correct _,(simple_agree _ _ _ _ hv he).mpr (simple_from ..)⟩
#print axioms numeric_promised
end WirePromise
