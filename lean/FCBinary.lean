import PrimFixed
import PrimSerialize

/-! A variable regular vertex domain, fixed synchronous edge machine.
The numeric graph description computes the full variable vertex table;
the entire encoded edge table is a single constant independent of p. -/
namespace FCBinary
open Machines PrimDFA FixedBlocks SerializedReductions
variable {P A S : Type}
set_option maxHeartbeats 1000000

def bin (a : Table A) (f : Family P A S) :=
  fixed f a binaryAlphabet (binaryCode a)

noncomputable def vwire (a : Table A) (f : Family P A S) (p : P) : PrimWire.Flat := by
  classical
  exact asWire (bin a f) boolTable p

def ewire (a : Table A) (d : DFA (A × A)) :=
  serializeDFA binaryPairs (NoPadding.rejectPads (binaryE a d))

noncomputable def image (a : Table A) (f : Family P A S) (d : DFA (A × A)) (p : P) :
    GraphImage :=
  ⟨PrimWire.asImage (vwire a f p),ewire a d⟩

noncomputable def number (a : Table A) (f : Family P A S) (d : DFA (A × A)) (p : P) : Nat :=
  NatCodec.graphNumber (image a f d p)

theorem vwire_prim [Primcodable P] [Primcodable A] [Primcodable S]
    (a : Table A) (f : Family P A S) [FirstOrder f] : Primrec (vwire a f) := by
  classical
  letI : Primcodable (Buffer Bool (binaryCode a).width) := primTable (short binaryAlphabet _)
  letI : FirstOrder (bin a f) := fixed_prim _ _ _ _
  exact wire_prim (bin a f) boolTable

theorem number_prim [Primcodable P] [Primcodable A] [Primcodable S]
    (a : Table A) (f : Family P A S) [FirstOrder f] (d : DFA (A × A)) :
    Primrec (number a f d) :=
  PrimSerialize.encodePair_prim.comp
    ((vwire_prim a f).pair (Primrec.const (PrimWire.fromImage (ewire a d))))

theorem parse (a : Table A) (f : Family P A S) (d : DFA (A × A)) (p : P) :
    NatCodec.interpretGraph (number a f d p) = some (image a f d p) :=
  NatCodec.graph_index_correct _

def selfSim [DecidableEq S] (f : Family P A S) (p : P) : Simulates f (castFamily f) p :=
  ⟨fun x y => x = y.val, rfl, fun _ _ _ h => by subst_vars; rfl,
    fun _ _ h => by subst_vars; rfl⟩

theorem vertex_exact [DecidableEq S] (a : Table A) (f : Family P A S)
    (d : DFA (A × A)) (p : P) (w : List Bool) :
    acc (vertex (image a f d p)) w ↔ acc (binaryD a (castFamily f p)) w := by
  classical
  exact (wire_correct (bin a f) boolTable p w).trans (sim_correct _ _ _
    (fixedSim f (castFamily f) p a binaryAlphabet (binaryCode a) (selfSim f p)) w)

theorem edge_exact (a : Table A) (f : Family P A S)
    (d : DFA (A × A)) (p : P) (w : List (PadPair Bool)) :
    acc (edge (image a f d p)) w ↔ acc (NoPadding.rejectPads (binaryE a d)) w :=
  serialize_recognizes _ _ _

theorem word_exact [DecidableEq S] (a : Table A) (f : Family P A S)
    (d : DFA (A × A)) (p : P) (w : List Bool) :
    acc (vertex (image a f d p)) w ↔
    ∃ x, acc (castFamily f p) x ∧ w = encode (binaryCode a) x :=
  (vertex_exact a f d p w).trans (binary_vertex_image ..)

theorem pair_exact (a : Table A) (f : Family P A S)
    (d : DFA (A × A)) (p : P) (x y : List A) :
    acc (edge (image a f d p)) (zipPad (encode (binaryCode a) x) (encode (binaryCode a) y)) ↔
      sameLengthEdge d x y :=
  (edge_exact ..).trans ((NoPadding.padded_accept ..).trans (compiled_same_length_edge ..))

#print axioms number_prim
#print axioms parse
#print axioms word_exact
#print axioms pair_exact
end FCBinary
