import PrimCursor

namespace PrimC2
open Machines PrimDFA FixedBlocks PrimWire PrimCursor C2Filter PrimBC73
open RawHistory RawScanners RawPositive RawAssembly
variable {A : Type}
set_option maxHeartbeats 1500000

def cursorF (a : Table A) := remap (liftF (asFamily a)) (Prod.fst : Pair A → Letter A)
def simpleF (a : Table A) (d : DFA (PadPair A)) :=
  merge (static Flat (wild d)) (cursorF a) (· && ·)
def symF (a : Table A) (d : DFA (PadPair A)) :=
  merge (simpleF a d) (remap (simpleF a d) Prod.swap) (· || ·)
def bareF (a : Table A) (v : Table (Letter A)) (d : DFA (PadPair A)) :=
  fixed (symF a d) (prod v v) (prod binaryAlphabet binaryAlphabet) (pairCode (binaryCode v))
def edgeF (a : Table A) (v : Table (Letter A)) (d : DFA (PadPair A)) :=
  padd (bareF a v d)
def restrictF (a : Table A) (v : Table (Letter A)) (d : DFA (PadPair A)) (V : DFA Bool) :=
  merge (static Flat (rectangle V V)) (edgeF a v d) (· && ·)

def simple_sim (a : Table A) (d : DFA (PadPair A)) (p : Flat) :
    Simulates (simpleF a d) (fun z => filtered d (letterDFA a z)) p :=
  mergeSim _ _ _ _ p _ (static_sim _ p)
    (remapSim _ _ p Prod.fst (liftSim _ _ p (imageFamily_sim a p)))

def sym_sim (a : Table A) (d : DFA (PadPair A)) (p : Flat) :
    Simulates (symF a d) (fun z => symFiltered d (letterDFA a z)) p :=
  mergeSim _ _ _ _ p _ (simple_sim a d p) (remapSim _ _ p Prod.swap (simple_sim a d p))

def edge_sim (a : Table A) (v : Table (Letter A)) (d : DFA (PadPair A)) (p : Flat) :
    Simulates (edgeF a v d)
      (fun z => NoPadding.rejectPads (binaryE v (symFiltered d (letterDFA a z)))) p :=
  paddSim _ _ p (fixedSim _ _ p _ _ (pairCode (binaryCode v)) (sym_sim a d p))

def restrict_sim (a : Table A) (v : Table (Letter A)) (d : DFA (PadPair A)) (V : DFA Bool)
    (p : Flat) : Simulates (restrictF a v d V)
      (fun z => within V (NoPadding.rejectPads (binaryE v (symFiltered d (letterDFA a z))))) p :=
  mergeSim _ _ _ _ p _ (static_sim _ p) (edge_sim a v d p)

noncomputable def edgeFlat (a : Table A) (v : Table (Letter A)) (d : DFA (PadPair A))
    (V : DFA Bool) (w : List Nat) : Flat := by
  classical
  exact asWire (restrictF a v d V) SerializedReductions.binaryPairs (literalInput a w)

theorem edgeFlat_prim (a : Table A) (v : Table (Letter A)) (d : DFA (PadPair A)) (V : DFA Bool) :
    Primrec (edgeFlat a v d V) := by
  classical
  letI : Primcodable A := primTable a
  letI : Primcodable (Letter A) := primTable v
  letI : FirstOrder (asFamily a) := imageFamily_prim a
  letI : FirstOrder (liftF (asFamily a)) := lift_prim _ v
  letI : FirstOrder (cursorF a) := remap_prim _ _ Primrec.fst
  letI : Primcodable (wild d).S := primTable (wild d).tab
  letI : FirstOrder (static Flat (wild d)) := static_wire_prim _ (prod v v)
  letI : FirstOrder (simpleF a d) :=
    inferInstanceAs (FirstOrder (merge (static Flat (wild d)) (cursorF a) (· && ·)))
  letI : FirstOrder (remap (simpleF a d) Prod.swap) :=
    remap_prim _ _ (Primrec.snd.pair Primrec.fst)
  letI : FirstOrder (symF a d) :=
    inferInstanceAs (FirstOrder (merge (simpleF a d) (remap (simpleF a d) Prod.swap) (· || ·)))
  letI : Primcodable (Buffer (Bool × Bool) (pairCode (binaryCode v)).width) :=
    primTable (short (prod binaryAlphabet binaryAlphabet) _)
  letI : FirstOrder (bareF a v d) := fixed_prim _ _ _ _
  letI : FirstOrder (edgeF a v d) := padd_prim _ binaryAlphabet
  letI : Primcodable (rectangle V V).S := primTable (rectangle V V).tab
  letI : FirstOrder (static Flat (rectangle V V)) := static_wire_prim _ SerializedReductions.binaryPairs
  letI : FirstOrder (restrictF a v d V) :=
    inferInstanceAs (FirstOrder (merge (static Flat (rectangle V V)) (edgeF a v d) (· && ·)))
  have hp : Primrec (literalInput a) :=
    PrimLiteral.literal_prim.comp ((Primrec.const a.values.length).pair Primrec.id)
  exact (wire_prim _ SerializedReductions.binaryPairs).comp hp

theorem edgeFlat_exact [DecidableEq A] (a : Table A) (v : Table (Letter A)) (d : DFA (PadPair A))
    (V : DFA Bool) (s : List A) (x y : List Bool) :
    acc (deserializeDFA SerializedReductions.binaryPairs
      (asImage (edgeFlat a v d V (s.map (alphabetIndex a))))) (zipPad x y) ↔
    acc V x ∧ acc V y ∧ acc (NoPadding.rejectPads (binaryE v (symCompiler 2 s d))) (zipPad x y) := by
  classical
  let p := literalInput a (s.map (alphabetIndex a))
  have hL : ∀ w, acc (letterDFA a p) w ↔ w = s := PrimLiteral.literalOver_correct a s
  refine (wire_correct _ SerializedReductions.binaryPairs p _).trans
    ((sim_correct _ _ _ (restrict_sim a v d V p) _).trans ?_)
  simp only [within_zip,NoPadding.padded_accept,binaryE,compiler_correct,symFiltered_ok s _ hL]

#print axioms edgeFlat_prim
#print axioms edgeFlat_exact
end PrimC2
