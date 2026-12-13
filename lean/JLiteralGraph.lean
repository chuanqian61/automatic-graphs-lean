import JLiteral
import StandardC2
namespace JRealized
open Machines PrimDFA PrimWire PrimBC73 RawScanners RawAssembly FixedBlocks
open A07Standard FixedSource RawDegree JReduction WireInput WireC2
variable {Q G : Type}
set_option maxHeartbeats 1200000

def parsedBound (n : Nat) (d : Nat) (z : Prop) :=
  ∃ p, NatCodec.interpretGraph n = some p ∧
    (∀ (x : List Bool) (ys : List (List Bool)), ys.Nodup →
      (∀ y ∈ ys, acc (SerializedReductions.edge p) (zipPad x y)) →
      ys.length ≤ LinearDegree.peak (x.length/d)) ∧
    (z → ∃ cs, List.length cs=2 ∧
       coverPred (SerializedReductions.vertex p) (fun x y =>
         acc (SerializedReductions.edge p) (zipPad x y)) cs)

def extracted (v : DFA Bool) (e : DFA (Bool × Bool)) (f : Flat) := ∀ x y,
  acc (encE f) (zipPad x y) ↔ acc v x ∧ acc v y ∧ acc (NoPadding.rejectPads e) (zipPad x y)

theorem transported (v : DFA Bool) (e : DFA (Bool × Bool)) (f : Flat)
    (hf : extracted v e f) (h : RegularFamily v e 2) :
    ∃ cs, List.length cs=2 ∧ coverPred v (fun x y => acc (encE f) (zipPad x y)) cs := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨[c 0,c 1],rfl,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,ha⟩ := hc x hx
    exact ⟨c j,by rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>simp,ha⟩
  · intro d hd x y hx hy dx dy hh
    have hxy := (NoPadding.padded_accept ..).mp ((hf _ _).mp hh).2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact he 0 (by decide) x y hx hy dx dy hxy
    · exact he 1 (by decide) x y hx hy dx dy hxy

theorem parsed_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) (f : Flat)
    (hf : extracted (V q g) (E q g m s) f) :
    parsedBound (graphId (V q g) f) (binaryCode (RawClock.alphabet q g)).width
      (∃ n, Frames.run (Tape.next m) s n=none) := by
  let v := V q g
  let p : SerializedReductions.GraphImage := ⟨serializeDFA Machines.boolTable v,asImage f⟩
  refine ⟨p,NatCodec.graph_index_correct p,?_,?_⟩
  · intro x ys hn ha
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      apply bindegree q g m s x _ ((hf _ _).mp (ha y (by simp))).1 hn
      intro z hz
      obtain ⟨_,hv,he⟩ := (hf x z).mp (ha _ hz)
      exact ⟨hv,(NoPadding.padded_accept ..).mp he⟩
  · intro h
    have hv (x) : acc (SerializedReductions.vertex p) x ↔ acc v x := serialize_recognizes _ _ _
    simp only [coverPred,hv]
    exact transported v _ f hf (positive q g m s h)

theorem simple (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    WirePromise.simple (V q g) (NoPadding.rejectPads (E q g m s)) := by
  refine ⟨fun x hx h => binTwo q g m s x x hx hx ((NoPadding.padded_accept ..).mp h) rfl,?_⟩
  intro x y hx hy h
  rw [NoPadding.padded_accept] at h ⊢
  refine ⟨h.1,?_⟩
  obtain ⟨u,_,rfl⟩ := (binary_vertex_image ..).mp hx
  obtain ⟨v,_,rfl⟩ := (binary_vertex_image ..).mp hy
  have hh := (JCompiler.compiler_ok q g m s u v).mp ((compiled_same_length_edge ..).mp h)
  exact (compiled_same_length_edge ..).mpr ((JCompiler.compiler_ok q g m s v u).mpr hh.symm)

def strong (p : Nat → Prop) :=
  ∃ (v : DFA Bool) (f : Nat → Flat) (c : List Bool → Fin 2) (d : Nat),
    d>0 ∧ Primrec f ∧ ∀ n,
    promise (graphId v (f n)) c ∧ parsedBound (graphId v (f n)) d (p n) ∧
    (p n ↔ NatCodec.natRC (graphId v (f n))) ∧ (p n ↔ NatCodec.natRS (sepId (f n)))

theorem transfer (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Nat → Tape.Config Q G)
    (f : Nat → Flat) (hf : Primrec f) (he : ∀ n, extracted (V q g) (E q g m (s n)) (f n)) :
    strong (fun b => ∃ n, Frames.run (Tape.next m) (s b) n=none) := by
  let a := RawClock.alphabet q g
  let c := transportColor a tint 0
  refine ⟨V q g,f,c,_,(binaryCode a).pos,hf,?_⟩
  intro b
  have hn : ∃ w, acc (V q g) w :=
    ⟨_,(binary_vertex_image a (universal _) _).mpr ⟨[],rfl,rfl⟩⟩
  obtain ⟨hp,hr,hs⟩ := WireC2.transport _ _ _ hn (he b) c
    (fun x y hx hy h => binTwo q g m (s b) x y hx hy ((NoPadding.padded_accept ..).mp h))
    (simple q g m (s b))
  have h := (binary_iff q g m (s b)).symm.trans (ScopeEnd.family_iff ..)
  exact ⟨hp,parsed_ok q g m (s b) _ (he b),h.trans hr.symm,h.trans hs.symm⟩
#print axioms transfer
end JRealized
