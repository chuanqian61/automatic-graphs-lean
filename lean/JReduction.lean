import RectangleExact
import JCompiler
import RevReg
import NoPadding

/- No row DFA, graph language or shift correctness is assumed. -/
namespace JReduction
open RawGrammar JCompiler RawDegree Machines RevTape FixedBlocks
variable {Q G A : Type}

theorem toFamily {v : DFA A} {e : DFA (A × A)} {cs : List (DFA A)}
    (h : coverPred v (sameLengthEdge e) cs) : RegularFamily v e cs.length := by
  refine ⟨fun i => cs[i]?.getD v,?_,?_⟩
  · intro x hx
    obtain ⟨d,hd,ha⟩ := h.1 x hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hd
    exact ⟨i,hi,by simpa [List.getElem?_eq_getElem hi,he] using ha⟩
  · intro i hi
    simpa [List.getElem?_eq_getElem hi] using h.2 cs[i] (List.getElem_mem hi)

theorem fromFamily {v : DFA A} {e : DFA (A × A)} {k : Nat}
    (h : RegularFamily v e k) : ∃ cs, coverPred v (sameLengthEdge e) cs := by
  obtain ⟨c,hv,he⟩ := h
  refine ⟨(List.range k).map c,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hd⟩ := hv x hx
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,hd⟩
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    exact he i (List.mem_range.mp hi)

def V (q : Table Q) (g : Table G) :=
  binaryD (RawClock.alphabet q g) (universal _)
def E (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :=
  binaryE (RawClock.alphabet q g) (compiler q g m s)

theorem raw_eq (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    sameLengthEdge (compiler q g m s) = edge m s :=
  funext fun x => funext fun y => propext (compiler_ok q g m s x y)

theorem via_pad (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) (x y : Text Q G) :
    acc (NoPadding.rejectPads (compiler q g m s)) (zipPad x y) ↔ edge m s x y :=
  (NoPadding.padded_accept ..).trans (compiler_ok q g m s x y)

theorem positive (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (h : ∃ n, Frames.run (Tape.next m) s n=none) : RegularFamily (V q g) (E q g m s) 2 := by
  let a := RawClock.alphabet q g
  obtain ⟨t,ht⟩ := ((Frames.halting Tape.width s (Tape.next m)).symm.trans
    (Frames.bcl Tape.width s _ (Frames.functional (Tape.next m)))).mp h
  have hc := (RevTests.positive a (RawEnds.init_ok a s) (JCompiler.scanner_ok q g m)
    (RawEnds.final_ok a s) t ht).1
  rw [←raw_eq q g m s] at hc
  exact (binary_regular_family a (universal _) (compiler q g m s) 2).mpr (toFamily hc)

theorem binary_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    (∃ k, RegularFamily (V q g) (E q g m s) k) ↔ ∃ n, Frames.run (Tape.next m) s n=none := by
  let a := RawClock.alphabet q g
  constructor
  · rintro ⟨k,hk⟩
    have hh := fromFamily ((binary_regular_family a (universal _) (compiler q g m s) k).mp hk)
    rw [raw_eq] at hh
    exact (RevTests.restricted_iff a (RawEnds.init_ok a s) (JCompiler.scanner_ok q g m)
      (RawEnds.final_ok a s)).1.mp hh
  · exact fun h => ⟨2,positive q g m s h⟩

theorem binTwo (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    ∀ x y, acc (V q g) x → acc (V q g) y → sameLengthEdge (E q g m s) x y →
    transportColor (RawClock.alphabet q g) tint 0 x ≠ transportColor (RawClock.alphabet q g) tint 0 y :=
  transportColor_correct (RawClock.alphabet q g) (universal _) (compiler q g m s) tint 0
    (fun x y _ _ h => edge_two ((compiler_ok q g m s x y).mp h))

theorem bindegree (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (x : List Bool) (ys : List (List Bool)) (hx : acc (V q g) x) (nd : ys.Nodup)
    (h : ∀ y ∈ ys, acc (V q g) y ∧ sameLengthEdge (E q g m s) x y) :
    ys.length ≤ LinearDegree.peak (x.length / (binaryCode (RawClock.alphabet q g)).width) := by
  let a := RawClock.alphabet q g
  let c := binaryCode a
  let v := universal (Symbol Q G)
  let dec := fun y => (decodeWord a binaryAlphabet c y).getD []
  obtain ⟨u,_,rfl⟩ := (binary_vertex_image a v _).mp hx
  have recover (y) (hy : y ∈ ys) : y=FixedBlocks.encode c (dec y) := by
    obtain ⟨z,_,rfl⟩ := (binary_vertex_image a v _).mp (h y hy).1
    have he : decodeWord a binaryAlphabet c (FixedBlocks.encode c z) = some z :=
      (decodeWord_correct ..).mpr rfl
    change FixedBlocks.encode c z = FixedBlocks.encode c (dec (FixedBlocks.encode c z))
    simp [dec,he]
  have nd' : (ys.map dec).Nodup := by
    apply OutputGrowth.map_unique dec nd
    intro y hy z hz he
    rw [recover y hy,recover z hz,he]
  have hb : ∀ z ∈ ys.map dec, edge m s u z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have he := (h y hy).2
    rw [recover y hy] at he
    exact (compiler_ok q g m s _ _).mp ((compiled_same_length_edge a binaryAlphabet c (compiler q g m s) u (dec y)).mp he)
  have ht := raw_bound m s u _ nd' hb
  rw [List.length_map] at ht
  change ys.length ≤ LinearDegree.peak ((FixedBlocks.encode c u).length / c.width)
  rwa [encode_length,Nat.mul_div_cancel _ c.pos]

#print axioms binary_iff
#print axioms positive
#print axioms binTwo
#print axioms bindegree
end JReduction
