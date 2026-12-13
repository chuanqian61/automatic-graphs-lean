import PrimLane
import PrimFixed
import PrimPad
import PrimImageFamily
import PrimSerialize
import PrimLiteral
import WireSeed

namespace PrimBC73
open Machines PrimDFA PrimWire FixedBlocks
open BC73Raw
set_option maxHeartbeats 1000000

variable {A : Type}

def laneF (a : Table A) (c : DFA A) := seedLane c (asFamily a)
def literalInput (a : Table A) (w : List Nat) := PrimLiteral.literal (a.values.length,w)

def pairStatic (r : DFA (Option A × Option A)) :=
  static Flat (pairDFA r)

def maskStatic (A : Type) :=
  static Flat (maskDFA (A := A) (B := A))

def leftFam (a : Table A) (c : DFA A) :=
  remap (laneF a c) (Prod.fst : Letter A × Letter A → Letter A)

def rightFam (a : Table A) (c : DFA A) :=
  remap (laneF a c) (Prod.snd : Letter A × Letter A → Letter A)

def directedFam (a : Table A) (c : DFA A) (r : DFA (Option A × Option A)) :=
  merge (maskStatic A) (merge (leftFam a c)
    (merge (rightFam a c) (pairStatic r) (· && ·)) (· && ·)) (· && ·)

def symFam (a : Table A) (c : DFA A) (r : DFA (Option A × Option A)) :=
  let p := directedFam a c r
  merge p (remap p (fun x : Letter A × Letter A => (x.2,x.1))) (· || ·)

def vertexFam (a : Table A) (v : Table (Letter A)) (c : DFA A) :=
  fixed (laneF a c) v binaryAlphabet (binaryCode v)

def edgeBareFam (a : Table A) (v : Table (Letter A)) (c : DFA A) (r : DFA (Option A × Option A)) :=
  fixed (symFam a c r) (prod v v) (prod binaryAlphabet binaryAlphabet) (pairCode (binaryCode v))

def edgeFam (a : Table A) (v : Table (Letter A)) (c : DFA A) (r : DFA (Option A × Option A)) :=
  padd (edgeBareFam a v c r)

def letterDFA (a : Table A) (p : Flat) := deserializeDFA a (asImage p)

def laneF_sim (a : Table A) (c : DFA A) (p : Flat) :
    Simulates (laneF a c) (fun z => lane c (letterDFA a z)) p :=
  laneSim c (asFamily a) _ p (imageFamily_sim a p)

def directedF_sim (a : Table A) (c : DFA A) (r : DFA (Option A × Option A)) (p : Flat) :
    Simulates (directedFam a c r) (fun z => directed c (letterDFA a z) r) p :=
  mergeSim _ _ _ _ p _ (static_sim _ p) <|
  mergeSim _ _ _ _ p _ (remapSim _ _ p _ (laneF_sim a c p)) <|
  mergeSim _ _ _ _ p _ (remapSim _ _ p _ (laneF_sim a c p)) (static_sim _ p)

def symF_sim (a : Table A) (c : DFA A) (r : DFA (Option A × Option A)) (p : Flat) :
    Simulates (symFam a c r) (fun z => symmetrize c (letterDFA a z) r) p :=
  mergeSim _ _ _ _ p _ (directedF_sim a c r p) <|
    remapSim _ _ p _ (directedF_sim a c r p)

def vertexF_sim (a : Table A) (v : Table (Letter A)) (c : DFA A) (p : Flat) :
    Simulates (vertexFam a v c) (fun z => binaryD v (lane c (letterDFA a z))) p :=
  fixedSim _ _ p v binaryAlphabet (binaryCode v) (laneF_sim a c p)

def edgeF_sim (a : Table A) (v : Table (Letter A)) (c : DFA A) (r : DFA (Option A × Option A)) (p : Flat) :
    Simulates (edgeFam a v c r) (fun z => NoPadding.rejectPads (binaryE v (symmetrize c (letterDFA a z) r))) p :=
  paddSim _ _ p (fixedSim _ _ p _ _ (pairCode (binaryCode v)) (symF_sim a c r p))

noncomputable def numeric (a : Table A) (v : Table (Letter A)) (c : DFA A)
    (r : DFA (Option A × Option A)) (w : List Nat) : Nat := by
  classical
  exact PrimSerialize.encodePair (asWire (vertexFam a v c) Machines.boolTable (literalInput a w),
    asWire (edgeFam a v c r) SerializedReductions.binaryPairs (literalInput a w))

theorem static_wire_prim [Primcodable A] (d : DFA A) (a : Table A) :
    letI : Primcodable d.S := primTable d.tab
    FirstOrder (static Flat d) := by

  letI : Primcodable d.S := primTable d.tab
  letI : Fintype d.S := finiteTable d.tab
  letI : Finite d.S := Finite.of_fintype _
  letI : Fintype (d.S × A) := finiteTable (prod d.tab a)
  letI : Finite (d.S × A) := Finite.of_fintype _
  exact static_prim _

theorem numeric_prim (a : Table A) (v : Table (Letter A)) (c : DFA A)
    (r : DFA (Option A × Option A)) : Primrec (numeric a v c r) := by
  classical
  letI : Primcodable A := primTable a
  letI : Primcodable (Letter A) := primTable v
  letI : Primcodable (LaneMeta c.S) := primTable (metaTable c)
  letI : Primcodable RegOp := primTable regTable
  letI : FirstOrder (asFamily a) := imageFamily_prim a
  letI : FirstOrder (laneF a c) := lane_prim c (asFamily a) a
  letI : FirstOrder (leftFam a c) := remap_prim _ _ Primrec.fst
  letI : FirstOrder (rightFam a c) := remap_prim _ _ Primrec.snd
  letI : Primcodable (maskDFA (A := A) (B := A)).S := primTable (maskDFA (A:=A) (B:=A)).tab
  letI : Primcodable (pairDFA r).S := primTable (pairDFA r).tab
  letI : FirstOrder (maskStatic A) := static_wire_prim maskDFA (prod v v)
  letI : FirstOrder (pairStatic r) := static_wire_prim (pairDFA r) (prod v v)
  letI : FirstOrder (directedFam a c r) := inferInstanceAs
    (FirstOrder (merge (maskStatic A) (merge (leftFam a c)
      (merge (rightFam a c) (pairStatic r) (· && ·)) (· && ·)) (· && ·)))
  letI : FirstOrder (remap (directedFam a c r) (fun x : Letter A × Letter A => (x.2,x.1))) :=
    remap_prim _ _ (Primrec.snd.pair Primrec.fst)
  letI : FirstOrder (symFam a c r) := inferInstanceAs
    (FirstOrder (merge (directedFam a c r) (remap (directedFam a c r) (fun x : Letter A × Letter A => (x.2,x.1))) (· || ·)))
  letI : Primcodable (Buffer Bool (binaryCode v).width) := primTable (short binaryAlphabet _)
  letI : Primcodable (Buffer (Bool × Bool) (pairCode (binaryCode v)).width) :=
    primTable (short (prod binaryAlphabet binaryAlphabet) _)
  letI : FirstOrder (vertexFam a v c) := fixed_prim _ _ _ _
  letI : FirstOrder (edgeBareFam a v c r) := fixed_prim _ _ _ _
  letI : FirstOrder (edgeFam a v c r) := padd_prim _ binaryAlphabet
  have hp : Primrec (literalInput a) :=
    PrimLiteral.literal_prim.comp ((Primrec.const a.values.length).pair Primrec.id)
  exact PrimSerialize.encodePair_prim.comp
    (((wire_prim (vertexFam a v c) Machines.boolTable).pair
      (wire_prim (edgeFam a v c r) SerializedReductions.binaryPairs)).comp hp)

theorem numeric_computable (a : Table A) (v : Table (Letter A)) (c : DFA A)
    (r : DFA (Option A × Option A)) : Computable (numeric a v c r) :=
  (numeric_prim a v c r).to_comp

theorem bound_agree (v v' : DFA Bool) (e e' : DFA (PadPair Bool))
    (hv : ∀ w, acc v w ↔ acc v' w) (he : ∀ w, acc e w ↔ acc e' w) :
    boundedCliques v e ↔ boundedCliques v' e' := by
  unfold boundedCliques tupleClique
  simp only [hv,he]

theorem color_agree (v v' : DFA Bool) (e e' : DFA (PadPair Bool))
    (hv : ∀ w, acc v w ↔ acc v' w) (he : ∀ w, acc e w ↔ acc e' w) :
    finiteColor v e ↔ finiteColor v' e' := by
  unfold finiteColor properColor
  simp only [hv,he]

theorem correctness (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    let a := TapePatterns.symbolAlphabet q g
    let n := numeric a (letterAlphabet a) (TapePatterns.configDFA q g) (TapePatterns.stepDFA q g m)
      ((Tape.encode s).map (alphabetIndex a))
    (NatCodec.natBCL n ↔ SeededReductions.haltsAt m s) ∧
    (NatCodec.natFC n ↔ SeededReductions.haltsAt m s) := by
  classical
  let a := TapePatterns.symbolAlphabet q g
  let v := letterAlphabet a
  let c := TapePatterns.configDFA q g
  let r := TapePatterns.stepDFA q g m
  let p := literalInput a ((Tape.encode s).map (alphabetIndex a))
  let n := numeric a v c r ((Tape.encode s).map (alphabetIndex a))
  change (NatCodec.natBCL n ↔ _) ∧ (NatCodec.natFC n ↔ _)
  let graph : SerializedReductions.GraphImage :=
    ⟨asImage (asWire (vertexFam a v c) Machines.boolTable p),
      asImage (asWire (edgeFam a v c r) SerializedReductions.binaryPairs p)⟩
  have hn : n = NatCodec.graphNumber graph := by
    exact PrimSerialize.encodeGraph_exact _ _
  have hv (w) : acc (SerializedReductions.vertex graph) w ↔
      acc (SeededReductions.cliqueVertexFrom q g (letterDFA a p)) w :=
    (wire_correct _ Machines.boolTable p w).trans (sim_correct _ _ _ (vertexF_sim a v c p) w)
  have he (w) : acc (SerializedReductions.edge graph) w ↔
      acc (SeededReductions.cliqueEdgeFrom q g m (letterDFA a p)) w :=
    (wire_correct _ SerializedReductions.binaryPairs p w).trans (sim_correct _ _ _ (edgeF_sim a v c r p) w)
  have hL : ∀ w, acc (letterDFA a p) w ↔ w = Tape.encode s :=
    PrimLiteral.literalOver_correct a (Tape.encode s)
  rw [hn]
  constructor
  · rw [show NatCodec.natBCL (NatCodec.graphNumber graph) ↔
      boundedCliques (SerializedReductions.vertex graph) (SerializedReductions.edge graph) by
      simp [NatCodec.natBCL,NatCodec.graph_index_correct]]
    exact (bound_agree _ _ _ _ hv he).trans (SeededReductions.bcl_from_exact q g m s _ hL)
  · rw [show NatCodec.natFC (NatCodec.graphNumber graph) ↔
      finiteColor (SerializedReductions.vertex graph) (SerializedReductions.edge graph) by
      simp [NatCodec.natFC,NatCodec.graph_index_correct]]
    exact (color_agree _ _ _ _ hv he).trans (SeededReductions.fc_from_exact q g m s _ hL)

end PrimBC73
