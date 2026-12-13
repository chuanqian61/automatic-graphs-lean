import Faithful

namespace BC73Raw
open Machines Slots

def rr (d : DFA (Option A × Option A)) (x y : List A) := Machines.acc d (sourceConv x y)

def srcI (c i : DFA A) (a : List A) := Machines.acc c a ∧ Machines.acc i a

def srcR (c : DFA A) (d : DFA (Option A × Option A)) (a b : List A) :=
  Machines.acc c a ∧ Machines.acc c b ∧ rr d a b

def RawEdge (c i : DFA A) (d : DFA (Option A × Option A)) (x y : List (Letter A)) :=
  x.length=y.length ∧ Machines.acc (symmetrize c i d) (x.zip y)

def RawClique (c i : DFA A) (d : DFA (Option A × Option A)) (n : Nat) :=
  ∃ xs : List (List (Letter A)), xs.length=n ∧
    (∀ x ∈ xs, Machines.acc (lane c i) x) ∧ xs.Pairwise (RawEdge c i d)

theorem domain_slots (c : DFA A) (gs : Groups A) (h : gs.all (Segment.inDomain c) = true) :
    ∀ t, t < (layoutRow gs).width → Machines.acc c ((layoutRow gs).atSlot t) := by
  intro t ht
  change Machines.acc c (payloadAt (layoutSlots gs) t)
  rw [payload_getElem ht]
  exact (layout_domain c gs).mp h _ (List.getElem_mem ht)

theorem eq_code_len {ss ts : List (Slot A)}
    (e : ss.map Slot.capacity = ts.map Slot.capacity) :
    (code ss).length=(code ts).length := by
  have h := congrArg List.length ((aligned ss ts).mpr e)
  simpa using h

theorem capacities_width {ss ts : List (Slot A)}
    (e : ss.map Slot.capacity = ts.map Slot.capacity) : ss.length=ts.length := by
  have h := congrArg List.length e
  simpa using h

theorem raw_dir_aligned (c i : DFA A) (d : DFA (Option A × Option A)) (gs ts : Groups A)
    (e : (layoutSlots gs).map Slot.capacity = (layoutSlots ts).map Slot.capacity)
    (vg : acc (lane c i) (code (layoutSlots gs))) (vt : acc (lane c i) (code (layoutSlots ts))) :
    acc (directed c i d) ((code (layoutSlots gs)).zip (code (layoutSlots ts))) ↔
      Links (rr d) (layoutRow gs) (layoutRow ts) := by
  rw [directed_ok _ _ _ _ _ (eq_code_len e)]
  have hs := parse_code (layoutSlots gs)
  have ht := parse_code (layoutSlots ts)
  have fg : finishList c i (some (false,none)) (layoutSlots gs) = true := by
    have h := (lane_as_acc c i _).mp vg
    simpa [hs] using h
  have ft : finishList c i (some (false,none)) (layoutSlots ts) = true := by
    have h := (lane_as_acc c i _).mp vt
    simpa [ht] using h
  simpa [hs,ht,e,fg,ft] using paired_layout_links d gs ts (capacities_width e)

theorem raw_dir_sound (c i : DFA A) (d : DFA (Option A × Option A)) (gs ts : Groups A)
    (len : (code (layoutSlots gs)).length = (code (layoutSlots ts)).length)
    (e : acc (directed c i d) ((code (layoutSlots gs)).zip (code (layoutSlots ts)))) :
    Links (rr d) (layoutRow gs) (layoutRow ts) := by
  obtain ⟨ss,tt,hs,ht,hcap,_,_,_⟩ := (directed_ok c i d _ _ len).mp e
  rw [parse_code] at hs ht
  cases hs
  cases ht
  exact (paired_layout_links d gs ts (capacities_width hcap)).mp ‹_›

theorem raw_pair_sound (c i : DFA A) (d : DFA (Option A × Option A)) (gs ts : Groups A)
    (vg : gs.all (Segment.inDomain c) = true) (vt : ts.all (Segment.inDomain c) = true)
    (e : RawEdge c i d (code (layoutSlots gs)) (code (layoutSlots ts))) :
    Adj (srcR c d) (layoutRow gs) (layoutRow ts) := by
  have boost (us vs : Groups A) (vu : us.all (Segment.inDomain c) = true)
      (vv : vs.all (Segment.inDomain c) = true) (e : Links (rr d) (layoutRow us) (layoutRow vs)) :
      Links (srcR c d) (layoutRow us) (layoutRow vs) := by
    refine ⟨e.1,?_⟩
    intro b hb
    obtain ⟨a,ha,al,ar,hspan,H⟩ := e.2 b hb
    refine ⟨a,ha,al,ar,hspan,?_⟩
    intro t ht
    have tw : t<(layoutRow vs).width := Nat.lt_of_lt_of_le ht.2 ((layoutShape vs).1 a ha).2
    exact ⟨domain_slots c us vu t (e.1.symm ▸ tw),domain_slots c vs vv t tw,H t ht⟩
  rcases (symmetrize_ok _ _ _ _ _).mp e.2 with ed|ed
  · exact Or.inl (boost _ _ vg vt (raw_dir_sound c i d gs ts e.1 ed))
  · exact Or.inr (boost _ _ vt vg (raw_dir_sound c i d ts gs e.1.symm ed))

theorem raw_vertex_sound (c i : DFA A) (gs : Groups A)
    (dom : gs.all (Segment.inDomain c) = true)
    (seed : gs.any (Segment.hasSeed i) = true) :
    Legal (srcI c i) (layoutRow gs) := by
  refine ⟨layoutShape gs,?_⟩
  obtain ⟨b,hb,h⟩ := (layout_seed i gs).mp seed
  exact ⟨b,hb,fun t ht => ⟨domain_slots c gs dom t (Nat.lt_of_lt_of_le ht.2 ((layoutShape gs).1 b hb).2), h t ht⟩⟩

theorem raw_clique_sound (c i : DFA A) (d : DFA (Option A × Option A)) (n : Nat) :
    RawClique c i d n → Slots.Clique (srcI c i) (srcR c d) n := by
  classical
  rintro ⟨xs,hl,vs,es⟩
  let get : List (Letter A) → Groups A := fun x =>
    if e : Machines.acc (lane c i) x then Classical.choose ((lane_all_layouts c i x).mp e) else []
  have getOK (x : List (Letter A)) (e : Machines.acc (lane c i) x) :
      code (layoutSlots (get x)) = x ∧ (get x).all (Segment.inDomain c) = true ∧
        (get x).any (Segment.hasSeed i) = true := by
    simp only [get,dif_pos e]
    exact Classical.choose_spec ((lane_all_layouts c i x).mp e)
  refine ⟨xs.map (layoutRow ∘ get),by simpa,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact raw_vertex_sound c i _ (getOK a (vs a ha)).2.1 (getOK a (vs a ha)).2.2
  · rw [List.pairwise_map]
    refine es.imp_of_mem ?_
    intro x y hx hy hxy
    obtain ⟨a,h1,_⟩ := getOK x (vs x hx)
    obtain ⟨b,h2,_⟩ := getOK y (vs y hy)
    apply raw_pair_sound c i d _ _ h1 h2
    simpa [a,b] using hxy

#print axioms raw_clique_sound

end BC73Raw

namespace BC73Raw
open Machines Slots Frames

theorem packed_link (x y : Frames.Packed (List A)) (hx : Shape x.body) (hy : Shape y.body)
    (d : DFA (Option A × Option A)) (e : Links (rr d) x.body y.body) :
    Links (rr d) (layoutRow (packedLayout x)) (layoutRow (packedLayout y)) := by
  have lx := build_row_same x.body hx (fun j => x.cap j - (x.body.atSlot j).length)
  have ly := build_row_same y.body hy (fun j => y.cap j - (y.body.atSlot j).length)
  refine ⟨lx.1.trans (e.1.trans ly.1.symm),?_⟩
  intro b hb
  obtain ⟨a,ha,al,ar,sp,steps⟩ := e.2 b (lx.2.1 ▸ hb)
  refine ⟨a,ly.2.1.symm ▸ ha,al,ar,sp,?_⟩
  intro j hj
  have ht : j < y.body.width := Nat.lt_of_lt_of_le hj.2 (hy.1 _ ha).2
  change rr d ((layoutRow (packedLayout x)).atSlot j) ((layoutRow (packedLayout y)).atSlot j)
  simp only [packedLayout]
  rw [lx.2.2 j (e.1.symm ▸ ht),ly.2.2 j ht]
  exact steps j hj

theorem packed_raw_edge (c i : DFA A) (d : DFA (Option A × Option A))
    (x y : Frames.Packed (List A))
    (vx : Frames.vertex List.length (Machines.acc i) x) (vy : Frames.vertex List.length (Machines.acc i) y)
    (dx : ∀ j<x.body.width, Machines.acc c (x.body.atSlot j))
    (dy : ∀ j<y.body.width, Machines.acc c (y.body.atSlot j))
    (e : Frames.edge (rr d) x y) : RawEdge c i d (packedCode x) (packedCode y) := by
  have w : x.body.width=y.body.width := by
    rcases e.1 with h | h
    · exact h.1
    · exact h.1.symm
  have hx := vx.1.1
  have hy := vy.1.1
  have ce := packed_alignment x y hx hy w vx.2 vy.2 e.2
  have vg := packed_raw c i x vx dx
  have vt := packed_raw c i y vy dy
  refine ⟨eq_code_len ce,(symmetrize_ok _ _ _ _ _).mpr ?_⟩
  rcases e.1 with ex | ey
  · exact Or.inl ((raw_dir_aligned c i d _ _ ce vg vt).mpr (packed_link _ _ hx hy d ex))
  · exact Or.inr ((raw_dir_aligned c i d _ _ ce.symm vt vg).mpr (packed_link _ _ hy hx d ey))

abbrev Config (c : DFA A) := { w : List A // Machines.acc c w }

def drop {c : DFA A} (x : Frames.Packed (Config c)) : Frames.Packed (List A) :=
  ⟨⟨x.body.width,x.body.blocks,fun j => (x.body.atSlot j).val⟩, x.cap⟩

theorem drop_domain (c : DFA A) (x : Frames.Packed (Config c)) :
    ∀ j<x.body.width, Machines.acc c ((drop x).body.atSlot j) :=
  fun j _ => (x.body.atSlot j).property

theorem drop_vertex (c i : DFA A) (x : Frames.Packed (Config c))
    (h : Frames.vertex (fun u : Config c => u.val.length) (fun u => Machines.acc i u.val) x) :
    Frames.vertex List.length (Machines.acc i) (drop x) := h

theorem drop_edge (d : DFA (Option A × Option A)) (x y : Frames.Packed (Config c))
    (h : Frames.edge (fun a b : Config c => rr d a.val b.val) x y) :
    Frames.edge (rr d) (drop x) (drop y) := h

theorem walk_config (c i : DFA A) (d : DFA (Option A × Option A)) {n : Nat}
    (h : Slots.Walk (srcI c i) (srcR c d) n) :
    Slots.Walk (fun u : Config c => Machines.acc i u.val)
      (fun a b : Config c => rr d a.val b.val) n := by
  classical
  obtain ⟨f,hi,hs⟩ := h
  have hc : ∀ j≤n, Machines.acc c (f j) := by
    intro j hj
    cases j with
    | zero => exact hi.1
    | succ j => exact (hs j (by omega)).2.1
  let u : Nat → Config c := fun j => if h : j≤n then ⟨f j,hc j h⟩ else ⟨f 0,hi.1⟩
  refine ⟨u,?_,?_⟩
  · simpa [u] using hi.2
  · intro j hj
    have h1 : j≤n := by omega
    have h2 : j+1≤n := by omega
    simpa [u,h1,h2] using (hs j hj).2.2

theorem raw_clique_complete (c i : DFA A) (d : DFA (Option A × Option A)) (n : Nat) :
    Slots.Walk (srcI c i) (srcR c d) n → RawClique c i d (n+1) := by
  intro h
  have hg := (Frames.padded_exact (fun u : Config c => u.val.length)
    (fun u => Machines.acc i u.val) (fun a b => rr d a.val b.val) n).mpr (walk_config c i d h)
  obtain ⟨l,hl,hv,he⟩ := hg
  refine ⟨l.map (packedCode ∘ drop),by simpa,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact packed_raw c i (drop u) (drop_vertex c i u (hv u hu)) (drop_domain c u)
  · rw [List.pairwise_map]
    refine he.imp_of_mem ?_
    intro x y hx hy e
    exact packed_raw_edge c i d (drop x) (drop y)
      (drop_vertex c i x (hv x hx)) (drop_vertex c i y (hv y hy))
      (drop_domain c x) (drop_domain c y) (drop_edge d x y e)

theorem bc73_raw_exact (c i : DFA A) (d : DFA (Option A × Option A)) (n : Nat) :
    RawClique c i d (n+1) ↔ Slots.Walk (srcI c i) (srcR c d) n :=
  ⟨fun h => Slots.sound (raw_clique_sound c i d (n+1) h), raw_clique_complete c i d n⟩

#print axioms raw_clique_complete
#print axioms bc73_raw_exact

end BC73Raw

namespace BC73Raw
open Machines Slots

def RawBounded (c i : DFA A) (d : DFA (Option A × Option A)) :=
  ∃ k, ∀ n, RawClique c i d n → n≤k

theorem bc73_raw_bounded (c i : DFA A) (d : DFA (Option A × Option A)) :
    RawBounded c i d ↔ ∃ k, ¬ Slots.Walk (srcI c i) (srcR c d) k := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,fun hw => ?_⟩
    have bad := hk _ ((bc73_raw_exact c i d k).mpr hw)
    omega
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have hw := (bc73_raw_exact c i d n).mp hn
      by_cases e : n+1≤k
      · exact e
      · obtain ⟨f,hi,hs⟩ := hw
        exact False.elim (hk ⟨f,hi,fun j hj => hs j (by omega)⟩)

theorem no_directed_loop (c i : DFA A) (d : DFA (Option A × Option A)) (x : List (Letter A)) :
    ¬ Machines.acc (directed c i d) (x.zip x) := by
  intro h
  have v : Machines.acc (lane c i) x := by
    have eq := (directed_ok c i d x x rfl).mp h
    obtain ⟨a,_,ha,_,_,hd,_,_⟩ := eq
    exact (lane_as_acc c i x).mpr ⟨a,ha,hd⟩
  obtain ⟨gs,hx,_,hd⟩ := (lane_all_layouts c i x).mp v
  rw [← hx] at h
  have link := raw_dir_sound c i d gs gs rfl h
  have v' : Legal (Machines.acc i) (layoutRow gs) :=
    ⟨layoutShape gs,(layout_seed i gs).mp hd⟩
  have bad := Slots.lower v' link
  omega

theorem raw_no_loop (c i : DFA A) (d : DFA (Option A × Option A)) (x : List (Letter A)) :
    ¬ RawEdge c i d x x := by
  intro h
  exact ((symmetrize_ok _ _ _ _ _).mp h.2).elim (no_directed_loop _ _ _ _) (no_directed_loop _ _ _ _)

theorem raw_symmetric (c i : DFA A) (d : DFA (Option A × Option A)) (x y : List (Letter A))
    (h : RawEdge c i d x y) : RawEdge c i d y x :=
  ⟨h.1.symm,(symmetrize_ok _ _ _ _ _).mpr ((symmetrize_ok _ _ _ _ _).mp h.2).symm⟩

#print axioms bc73_raw_bounded
#print axioms raw_no_loop
#print axioms raw_symmetric
end BC73Raw
