import WideShape
import WidePrimitive

/- Numeric reduction on the mixed-key graph, *not* a transfer of shape from a
   different graph.  The partial function, finite components, diameter,
   primitive recursive ordinary coloring and regular-color dichotomy all
   refer to the identical deserialized edge. -/
namespace WideBinary
open Machines FixedBlocks FixedSource A07Standard PrimWire PrimDFA JRealized
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))
set_option maxHeartbeats 1400000

def decoded := PrimFeed.read a binaryAlphabet (binaryCode a) (fun xs x => xs ++ [x]) []

theorem decoded_prim [Primcodable (Sym Q)] : Primrec (decoded a) :=
  PrimFeed.read_prim a binaryAlphabet (binaryCode a) _ [] Primrec.list_concat

theorem decoded_ok (xs : List (Sym Q)) : decoded a (encode (binaryCode a) xs) = xs := by
  have h (us : List (Sym Q)) : xs.foldl (fun vs v => vs ++ [v]) us = us ++ xs := by
    induction xs generalizing us with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [decoded,PrimFeed.read_encoded,h,List.nil_append]

def binaryPaint := Shadow.paint S a ∘ decoded a

theorem prim_binaryPaint : Primrec (binaryPaint S a) := by
  letI := primTable a
  exact (Shadow.primPaint S a).comp (decoded_prim a)

variable (q : Table (FoldedTape.State Q)) (g : Table (FoldedTape.Cell TapeAlphabet))

theorem proper (b : ℕ) :
    properColor (V a) (NoPadding.rejectPads (E S a q g b)) (binaryPaint S a) := by
  intro x y hx hy h
  have hD (u v) (e : D S a b u v) : binaryPaint S a u ≠ binaryPaint S a v := by
    obtain ⟨s,t,he,rfl,rfl⟩ := e
    simp only [binaryPaint,Function.comp_apply,decoded_ok]
    exact Shadow.proper S a s t (.inl ⟨b,he⟩)
  exact ((encoded S a q g b x y).mp ⟨hx,hy,h⟩).elim (hD x y) (fun e => (hD y x e).symm)

def SizedOutputs (v : DFA Bool) (e : Flat) (c : List Bool → Fin 2) (p : Prop) :=
  StrongC2.Outputs v e c p ∧
  ∃ r, NatCodec.interpretGraph (WireC2.graphId v e)=some r ∧
    Shape (fun x y => acc (SerializedReductions.edge r) (zipPad x y))

def ForestStrong (p : ℕ → Prop) : Prop :=
  ∃ (v : DFA Bool) (f : ℕ → Flat) (c : List Bool → Fin 2), Primrec f ∧ Primrec c ∧
    ∀ b, SizedOutputs v (f b) c (p b)

theorem emit (b : ℕ) {e : Flat} (he : extracted (V a) (E S a q g b) e) :
    SizedOutputs (V a) e (binaryPaint S a)
      (∃ n, Frames.run (Tape.next (tape S)) (seed S b) n=none) := by
  have hne : ∃ w, acc (V a) w :=
    ⟨encode (binaryCode a) [],(compiled_on_encoding ..).mpr rfl⟩
  have hs := simple S a q g b
  have h := WireC2.transport (V a) (NoPadding.rejectPads (E S a q g b)) e hne he
    (binaryPaint S a) (proper S a q g b) hs
  have ht := (binary_iff S a q g b).symm
  exact ⟨⟨h.1,StrongC2.exactRS _ _ _ he hs,
    fun hp => StrongC2.two_of_family _ _ _ he (positive S a q g b hp),
    ht.trans h.2.1.symm,ht.trans h.2.2.symm⟩,parsedShape S a q g b he⟩

include a q g in
theorem forest_source :
    ForestStrong (fun b => ∃ n,Frames.run (Tape.next (tape S)) (seed S b) n=none) := by
  obtain ⟨f,hf,he⟩ := toBinary a (V a) (dag_realized S a (suffix S a q g))
  exact ⟨V a,f,binaryPaint S a,hf,prim_binaryPaint S a,fun b => emit S a q g b (he b)⟩

theorem forest_hard : ForestStrong halts := by
  obtain ⟨Q,hQ,S,hs⟩ := calibrated
  letI := hQ
  let q := WireInput.fixedState (witnessTable Q)
  let g := NativeInput.finiteCell (witnessTable TapeAlphabet)
  exact (funext (fun b => propext (hs b))) ▸ forest_source S (RawClock.alphabet q g) q g

theorem forest_RE (p : ℕ → Prop) (hp : REPred p) :
    ∃ (v : DFA Bool) (f : ℕ → Flat) (c : List Bool → Fin 2), Computable f ∧ Primrec c ∧
      ∀ b, SizedOutputs v (f b) c (p b) := by
  obtain ⟨f,hf,he⟩ := fixedInput_manyOne hp
  obtain ⟨v,g,c,hg,hc,h⟩ := forest_hard
  exact ⟨v,g ∘ f,c,hg.to_comp.comp hf,hc,fun b => (propext (he b)).symm ▸ h (f b)⟩

#print axioms prim_binaryPaint
#print axioms forest_hard
#print axioms forest_RE
end WideBinary
