import BC73Colors
import NoPadding
import GraphFiniteness

namespace BC73Raw
open Machines FixedBlocks

def tapePublicE (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :=
  NoPadding.rejectPads (tapeBinaryE q g m)

theorem tape_public_accept (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (x y : List Bool) :
    Machines.acc (tapePublicE q g m) (zipPad x y) ↔
      sameLengthEdge (tapeBinaryE q g m) x y := NoPadding.padded_accept _ _ _

theorem pairs_as_tuple (v : DFA A) (e : DFA (PadPair A))
    (hl : ∀ w, acc v w → ¬acc e (zipPad w w)) (n : Nat) :
    (∃ xs : List (List A), xs.length = n ∧ (∀ x ∈ xs, acc v x) ∧
      xs.Pairwise (fun x y => acc e (zipPad x y))) ↔
    ∃ ws : Fin n → List A, tupleClique v e ws := by
  constructor
  · rintro ⟨xs,rfl,hv,he⟩
    refine ⟨fun i => xs[i.val], fun i => hv _ (List.getElem_mem _), ?_⟩
    intro i j hij
    have ha := (List.pairwise_iff_getElem.mp he) i.val j.val i.isLt j.isLt hij
    refine ⟨?_,ha⟩
    intro h
    change xs[i.val] = xs[j.val] at h
    rw [← h] at ha
    exact hl _ (hv _ (List.getElem_mem _)) ha
  · rintro ⟨ws,h⟩
    refine ⟨(List.finRange n).map ws,by simp,?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact h.1 i
    · rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j hi hj hij
      have a : i < n := by simpa using hi
      have b : j < n := by simpa using hj
      simpa [List.getElem_finRange] using (h.2 ⟨i,a⟩ ⟨j,b⟩ hij).2

theorem bc73_public_bounded (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    boundedCliques (tapeBinaryD q g m) (tapePublicE q g m) ↔
      ∃ n, Frames.run (Tape.next m) (Tape.start m) n = none := by
  have hl : ∀ w, acc (tapeBinaryD q g m) w →
      ¬ acc (tapePublicE q g m) (zipPad w w) := by
    intro w hw h
    exact binary_no_loop q g m w hw ((tape_public_accept ..).mp h)
  unfold boundedCliques
  simp only [← pairs_as_tuple _ _ hl,tape_public_accept]
  exact bc73_binary_tape_halts q g m

theorem bc73_public_finite (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    finiteColor (tapeBinaryD q g m) (tapePublicE q g m) ↔
      ∃ n, Frames.run (Tape.next m) (Tape.start m) n = none := by
  constructor
  · intro h
    exact (bc73_public_bounded ..).mp (finite_mono_bound _ _ h)
  · rintro ⟨n,h⟩
    obtain ⟨f,hf⟩ := palette_from_family _ _ _ (bc73_binary_tape_regular q g m n h)
    refine ⟨n,f,?_⟩
    intro x y hx hy he
    exact hf x y hx hy ((tape_public_accept ..).mp he)

theorem bc73_public_regular (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    regularColor (tapeBinaryD q g m) (tapePublicE q g m) ↔
      ∃ n, Frames.run (Tape.next m) (Tape.start m) n = none := by
  constructor
  · intro h
    exact (bc73_public_finite ..).mp (regular_mono_finite _ _ h)
  · rintro ⟨n,h⟩
    obtain ⟨cs,vc,es⟩ := bc73_binary_tape_regular q g m n h
    refine ⟨(List.range n).map cs, ?_,?_⟩
    · intro x hx
      obtain ⟨j,hj,ha⟩ := vc x hx
      exact ⟨cs j,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,ha⟩
    · intro k hk x y vx vy px py e
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
      exact es j (List.mem_range.mp hj) x y vx vy px py ((tape_public_accept ..).mp e)

theorem bc73_public_simple (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    (∀ x, Machines.acc (tapeBinaryD q g m) x →
      ¬ Machines.acc (tapePublicE q g m) (zipPad x x)) ∧
    ∀ x y, Machines.acc (tapeBinaryD q g m) x → Machines.acc (tapeBinaryD q g m) y →
      Machines.acc (tapePublicE q g m) (zipPad x y) →
        Machines.acc (tapePublicE q g m) (zipPad y x) := by
  constructor
  · intro x hx h
    exact binary_no_loop q g m x hx ((tape_public_accept ..).mp h)
  · intro x y hx hy h
    obtain ⟨u,_,rfl⟩ := (binary_vertex_image ..).mp hx
    obtain ⟨v,_,rfl⟩ := (binary_vertex_image ..).mp hy
    apply (tape_public_accept ..).mpr
    apply (compiled_same_length_edge ..).mpr
    exact raw_symmetric _ _ _ _ _ ((compiled_same_length_edge ..).mp ((tape_public_accept ..).mp h))

#print axioms bc73_public_simple
#print axioms bc73_public_bounded
#print axioms bc73_public_finite
#print axioms bc73_public_regular
end BC73Raw
