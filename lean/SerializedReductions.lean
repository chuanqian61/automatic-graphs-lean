import DFAImage
import ScopeEnd
import BC73Public

namespace SerializedReductions
open Machines

def binaryPairs : Table (PadPair Bool) :=
  prod (optionTable boolTable) (optionTable boolTable)

structure GraphImage where
  vertices : DFAImage
  edges : DFAImage
  deriving Repr

def encodeGraph (v : DFA Bool) (e : DFA (PadPair Bool)) : GraphImage :=
  ⟨serializeDFA boolTable v,serializeDFA binaryPairs e⟩

def vertex (g : GraphImage) := deserializeDFA boolTable g.vertices
def edge (g : GraphImage) := deserializeDFA binaryPairs g.edges

theorem vc (v : DFA Bool) (e : DFA (PadPair Bool)) (w : List Bool) :
    acc (vertex (encodeGraph v e)) w ↔ acc v w := serialize_recognizes _ _ _
theorem ec (v : DFA Bool) (e : DFA (PadPair Bool)) (w : List (PadPair Bool)) :
    acc (edge (encodeGraph v e)) w ↔ acc e w := serialize_recognizes _ _ _

def cliqueOut (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : GraphImage :=
  encodeGraph (BC73Raw.tapeBinaryD q g m) (BC73Raw.tapePublicE q g m)

def colorOut (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : GraphImage :=
  encodeGraph (RawReduction.tapeBinaryVertex q g) (ScopeEnd.compiledEdge q g m)

def diagonalImage : DFAImage := serializeDFA binaryPairs ScopeEnd.diagonalInput

def relationOut (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : DFAImage :=
  serializeDFA binaryPairs (ScopeEnd.relationInput q g m)

theorem clique_out (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    boundedCliques (vertex (cliqueOut q g m)) (edge (cliqueOut q g m)) ↔ RawReduction.halts m := by
  simpa only [cliqueOut,boundedCliques,tupleClique,vc,ec]
    using BC73Raw.bc73_public_bounded q g m

theorem ordinary_out (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    finiteColor (vertex (cliqueOut q g m)) (edge (cliqueOut q g m)) ↔ RawReduction.halts m := by
  simpa only [cliqueOut,finiteColor,properColor,vc,ec]
    using BC73Raw.bc73_public_finite q g m

theorem regular_out (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    regularColor (vertex (colorOut q g m)) (edge (colorOut q g m)) ↔ RawReduction.halts m := by
  simpa only [colorOut,regularColor,colorCover,vc,ec] using ScopeEnd.tape_regular_color_iff q g m

theorem promised_out (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    properColor (vertex (colorOut q g m)) (edge (colorOut q g m)) (ScopeEnd.sameMachineTwoColor q g) := by
  simpa only [colorOut,properColor,vc,ec] using ScopeEnd.tape_finite_color q g m

theorem diagonal_out (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    (∃ rs : List (DFA Bool × DFA Bool),
      recognizedSep (deserializeDFA binaryPairs diagonalImage)
        (deserializeDFA binaryPairs (relationOut q g m)) rs) ↔ RawReduction.halts m := by
  simpa only [diagonalImage,relationOut,recognizedSep,serialize_recognizes]
    using ScopeEnd.tape_diagonal_iff q g m

#print axioms clique_out
#print axioms ordinary_out
#print axioms regular_out
#print axioms promised_out
#print axioms diagonal_out

end SerializedReductions
