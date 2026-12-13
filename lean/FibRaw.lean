import FibSlots
import RawGraph

namespace FibSlots
open BC73Raw Machines Slots
variable {A : Type} {b : Nat}

theorem list_width (s : List (Slot A)) (h : ∀ e ∈ s, e.capacity=b) :
    (code s).length = s.length * (b+1) := by
  induction s with
  | nil => simp [code]
  | cons e s ih =>
    have ha := h e (by simp)
    have hb := ih (fun x hx => h x (by simp [hx]))
    have he : (codeSlot e).length=b+1 := by
      simp [codeSlot]; unfold Slot.capacity at ha; omega
    change (codeSlot e ++ code s).length = (s.length+1)*(b+1)
    rw [List.length_append,he,hb,Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_packed (x : Row (List A)) (hx : Shape x)
    (g : ∀ t<x.width, (x.atSlot t).length ≤ b) :
    (packedCode ⟨x,fun _=>b⟩).length = x.width * (b+1) := by
  let y : Frames.Packed (List A) := ⟨x,fun _=>b⟩
  have l : (layoutSlots (packedLayout y)).length=x.width :=
    (build_row_same y.body hx _).1
  have h : ∀ e ∈ layoutSlots (packedLayout y), e.capacity = b := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
    exact packed_caps y hx g j hj
  exact (list_width _ h).trans (congrArg (fun t=>t*(b+1)) l)

theorem fibRaw (c i : DFA A) (d : DFA (Option A × Option A))
    (f : Nat → List A) (n : Nat) (hi : srcI c i (f 0))
    (h : ∀ j, j+1<n → srcR c d (f j) (f (j+1)))
    (g : ∀ j, j<n → (f j).length ≤ b) :
    ∃ xs : List (List (Letter A)), xs.length = n ∧
      (∀ x ∈ xs, Machines.acc (lane c i) x ∧
        x.length = (fib (n+2)-1)*(b+1) ∧
        ∃ s : List (Slot A), parse x = some s ∧ s.length+1=fib (n+2) ∧
          ∀ e ∈ s, e.capacity = b) ∧ xs.Pairwise (RawEdge c i d) := by
  obtain ⟨ys,hlen,hv,he⟩ := fibClique (R:=rr d) f n (Machines.acc i) hi.2
    (fun j hj => (h j hj).2.2)
  let p := fun x : Row (List A) => (⟨x, fun _ => b⟩ : Frames.Packed (List A))
  have hp : ∀ x ∈ ys, Frames.vertex List.length (Machines.acc i) (p x) ∧
      ∀ t<x.width, Machines.acc c (x.atSlot t) := by
    intro x hx
    refine ⟨⟨(hv x hx).1,?_⟩,?_⟩
    · intro t _
      obtain ⟨j,hj,ha⟩ := (hv x hx).2.2.2 t
      change (x.atSlot t).length ≤ b
      rw [ha]; exact g j hj
    · intro t _
      obtain ⟨j,hj,ha⟩ := (hv x hx).2.2.2 t
      rw [ha]
      cases j with
      | zero => exact hi.1
      | succ j => exact (h j hj).2.1
  refine ⟨ys.map (packedCode ∘ p),by simpa,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ha,hb⟩ := hp x hx
    have hw := (hv x hx).2.1
    refine ⟨packed_raw c i (p x) ha hb,?_,layoutSlots (packedLayout (p x)),
      parse_code _,?_,?_⟩
    · have hh : x.width=fib (n+2)-1 := by omega
      exact (length_packed x ha.1.1 ha.2).trans (congrArg (fun t => t*(b+1)) hh)
    · have hl : (layoutSlots (packedLayout (p x))).length=x.width :=
        (build_row_same (p x).body ha.1.1 _).1
      rw [hl,hw]
    · intro e hm
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hm
      exact packed_caps (p x) ha.1.1 ha.2 j hj
  · rw [List.pairwise_map]
    refine he.imp_of_mem ?_
    intro x y hx hy hxy
    exact packed_raw_edge c i d (p x) (p y) (hp x hx).1 (hp y hy).1
      (hp x hx).2 (hp y hy).2 ⟨Or.inl hxy, fun _ _ => rfl⟩

#print axioms fibRaw
end FibSlots
