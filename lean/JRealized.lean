import WireC2
import JReduction
import PortsCells
namespace JRealized
open Machines PrimDFA PrimWire PrimBC73 RawScanners RawAssembly FixedBlocks
variable {A : Type}
set_option maxHeartbeats 1200000

def Realized (a : Table A) (d : Nat → DFA A) : Prop :=
  ∃ f : Nat → Flat, Primrec f ∧ ∀ n w, acc (deserializeDFA a (asImage (f n))) w ↔ acc (d n) w

theorem fixedR (a : Table A) (d : DFA A) : Realized a (fun _ => d) :=
  ⟨fun _ => fromImage (serializeDFA a d),Primrec.const _,fun _ w => serialize_recognizes a d w⟩

theorem wordR (a : Table A) (w : Nat → List A)
    (h : Primrec (fun n => (w n).map (alphabetIndex a))) :
    Realized a (fun n => TapePatterns.wordDFA a (w n)) := by
  refine ⟨_,PrimLiteral.literal_prim.comp ((Primrec.const a.values.length).pair h),?_⟩
  intro n x
  exact (PrimLiteral.literalOver_correct a (w n) x).trans (TapePatterns.exactWord a (w n) x).symm

def idx (a : Table A) (f : Nat → Flat) : Family Nat A Nat :=
  let d := asFamily a
  ⟨d.states ∘ f,d.start ∘ f,d.step ∘ f,d.out ∘ f,
    fun n => d.start_mem (f n),fun n => d.step_mem (f n)⟩

theorem idx_prim [Primcodable A] (a : Table A) {f : Nat → Flat} (hf : Primrec f) :
    FirstOrder (idx a f) := by
  have h := imageFamily_prim a
  exact ⟨h.states.comp hf,h.start.comp hf,
    h.step.comp (((hf.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)).pair
       Primrec.snd), (h.out.comp (hf.comp Primrec.fst) Primrec.snd).to₂⟩

def idxSim (a : Table A) (f : Nat → Flat) (n : Nat) :
    Simulates (idx a f) (fun z => letterDFA a (f z)) n := by
  let h := imageFamily_sim a (f n)
  exact ⟨h.relate,h.init,h.step,h.out⟩

def sym (d : DFA (A × A)) := either d (preMap d Prod.swap)

def df (a : Table A) := asFamily (prod a a)
def sf (a : Table A) := merge (df a) (remap (df a) Prod.swap) (· || ·)
def bf (a : Table A) := fixed (sf a) (prod a a) (prod binaryAlphabet binaryAlphabet) (pairCode (binaryCode a))
def ef (a : Table A) := padd (bf a)
def rf (a : Table A) (v : DFA Bool) := merge (static Flat (rectangle v v)) (ef a) (· && ·)

def ds (a : Table A) (p : Flat) := letterDFA (prod a a) p
def sym_sim (a : Table A) (p : Flat) :
    Simulates (sf a) (fun z => sym (ds a z)) p :=
  mergeSim _ _ _ _ p _ (imageFamily_sim _ p) (remapSim _ _ p Prod.swap (imageFamily_sim _ p))
def edge_sim (a : Table A) (p : Flat) :
    Simulates (ef a) (fun z => NoPadding.rejectPads (binaryE a (sym (ds a z)))) p :=
  paddSim _ _ p (fixedSim _ _ p _ _ (pairCode (binaryCode a)) (sym_sim a p))
def restrict_sim (a : Table A) (v : DFA Bool) (p : Flat) :
    Simulates (rf a v) (fun z => within v (NoPadding.rejectPads (binaryE a (sym (ds a z))))) p :=
  mergeSim _ _ _ _ p _ (static_sim _ p) (edge_sim a p)

noncomputable def num (a : Table A) (v : DFA Bool) : Flat → Flat := by
  classical
  exact asWire (rf a v) SerializedReductions.binaryPairs

theorem num_prim (a : Table A) (v : DFA Bool) : Primrec (num a v) := by
  classical
  letI : Primcodable A := primTable a
  letI : FirstOrder (df a) := imageFamily_prim _
  letI : FirstOrder (remap (df a) Prod.swap) := remap_prim _ _ (Primrec.snd.pair Primrec.fst)
  letI : FirstOrder (sf a) :=
    inferInstanceAs (FirstOrder (merge (df a) (remap (df a) Prod.swap) (· || ·)))
  letI : Primcodable (Buffer (Bool × Bool) (pairCode (binaryCode a)).width) :=
    primTable (short (prod binaryAlphabet binaryAlphabet) _)
  letI : FirstOrder (bf a) := fixed_prim _ _ _ _
  letI : FirstOrder (ef a) := padd_prim _ binaryAlphabet
  letI : Primcodable (rectangle v v).S := primTable (rectangle v v).tab
  letI : FirstOrder (static Flat (rectangle v v)) := static_wire_prim _ SerializedReductions.binaryPairs
  letI : FirstOrder (rf a v) :=
    inferInstanceAs (FirstOrder (merge (static Flat (rectangle v v)) (ef a) (· && ·)))
  exact wire_prim _ SerializedReductions.binaryPairs

theorem toBinary (a : Table A) (v : DFA Bool) {d : Nat → DFA (A × A)}
    (h : Realized (prod a a) d) : ∃ f : Nat → Flat, Primrec f ∧
    ∀ n x y, acc (WireC2.encE (f n)) (zipPad x y) ↔ acc v x ∧ acc v y ∧
      acc (NoPadding.rejectPads (binaryE a (sym (d n)))) (zipPad x y) := by
  classical
  obtain ⟨f,hf,he⟩ := h
  refine ⟨_,(num_prim a v).comp hf,?_⟩
  intro n x y
  have hl (w) : acc (ds a (f n)) w ↔ acc (d n) w := he _ _
  refine (wire_correct _ SerializedReductions.binaryPairs (f n) _).trans
    ((sim_correct _ _ _ (restrict_sim a v (f n)) _).trans ?_)
  simp only [within_zip,NoPadding.padded_accept,binaryE,compiler_correct,sym,either_ok,preMap_ok,hl]

#print axioms toBinary
end JRealized
