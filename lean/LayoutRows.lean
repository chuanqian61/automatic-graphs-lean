import VertexLayout
import Interval

namespace BC73Raw
open Machines

def Segment.width (g : Segment A) : Nat := g.slots.length

theorem segment_positive (g : Segment A) : 0 < g.width := by
  cases g <;> simp [Segment.width,Segment.slots]

def Segment.blocks (g : Segment A) : List Slots.Block :=
  match g with
  | .outside _ => []
  | .block _ _ => [⟨0,g.width⟩]

theorem segBound (g : Segment A) (b : Slots.Block) (h : b ∈ g.blocks) :
    b.l < b.r ∧ b.r ≤ g.width := by
  cases g with
  | outside => simp [Segment.blocks] at h
  | block a as =>
    simp only [Segment.blocks,List.mem_singleton] at h
    subst b
    exact ⟨segment_positive _,Nat.le_refl _⟩

theorem segPair (g : Segment A) :
    g.blocks.Pairwise (fun b d => b.r ≤ d.l) := by
  cases g <;> simp [Segment.blocks]

def layoutBlocks : Groups A → List Slots.Block
  | [] => []
  | g::gs => g.blocks ++ (layoutBlocks gs).map (Slots.shift g.width)

def payloadAt (ss : List (Slot A)) (n : Nat) : List A :=
  ((ss[n]?).map Slot.data).getD []

def layoutRow (gs : Groups A) : Slots.Row (List A) :=
  ⟨(layoutSlots gs).length,layoutBlocks gs,payloadAt (layoutSlots gs)⟩

theorem layoutWidth (g : Segment A) (gs : Groups A) :
    (layoutRow (g::gs)).width = g.width + (layoutRow gs).width := by
  simp [layoutRow,layoutSlots,Segment.width]

theorem layoutShape (gs : Groups A) : Slots.Shape (layoutRow gs) := by
  induction gs with
  | nil => simp [Slots.Shape,layoutRow,layoutBlocks]
  | cons g gs ih =>
    change (∀ b ∈ g.blocks ++ (layoutBlocks gs).map (Slots.shift g.width),
      b.l < b.r ∧ b.r ≤ (layoutRow (g::gs)).width) ∧
      List.Pairwise (fun a b : Slots.Block => a.r ≤ b.l)
        (g.blocks ++ (layoutBlocks gs).map (Slots.shift g.width))
    rw [layoutWidth]
    refine ⟨?_, List.pairwise_append.mpr ⟨segPair g,?_,?_⟩⟩
    · intro b hb
      rcases List.mem_append.mp hb with hm | hm
      · have hh := segBound g b hm
        omega
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
        have hh := ih.1 d hd
        simp only [Slots.shift]
        omega
    · exact ih.2.map (Slots.shift g.width) (fun _ _ h => Nat.add_le_add_right h g.width)
    · intro b hb d hd
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      have ht := (segBound g b hb).2
      simp only [Slots.shift]
      omega

theorem at_append_left (ss ts : List (Slot A)) (t : Nat) (h : t<ss.length) :
    payloadAt (ss++ts) t = payloadAt ss t := by
  unfold payloadAt
  rw [List.getElem?_append_left h]

theorem at_append_right (ss ts : List (Slot A)) (t : Nat) (h : ss.length≤t) :
    payloadAt (ss++ts) t = payloadAt ts (t-ss.length) := by
  unfold payloadAt
  rw [List.getElem?_append_right h]

theorem segment_seed (i : DFA A) (g : Segment A) :
    g.hasSeed i = true ↔
      ∃ b ∈ g.blocks, ∀ t, Slots.inside b t → Machines.acc i (payloadAt g.slots t) := by
  cases g with
  | outside a => simp [Segment.hasSeed,Segment.blocks]
  | block a as =>
    simp only [Segment.hasSeed,Bool.and_eq_true, List.all_eq_true,Segment.blocks,
      List.mem_singleton,exists_eq_left,Slots.inside,Segment.width]
    constructor
    · rintro ⟨ha,hs⟩ t ht
      cases t with
      | zero => exact ha
      | succ t =>
        have lt : t<as.length := by simpa [Segment.slots] using ht.2
        have ht' := hs as[t] (List.getElem_mem lt)
        simpa [payloadAt, Segment.slots, Stuff.withHead, List.getElem?_eq_getElem,lt] using ht'
    · intro ht
      refine ⟨ht 0 ⟨by simp, segment_positive _⟩,?_⟩
      intro b hb
      obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem hb
      have h := ht (n+1) ⟨by simp,by simpa [Segment.slots] using lt⟩
      simpa [Machines.acc,payloadAt, Segment.slots, Stuff.withHead, List.getElem?_eq_getElem,lt] using h

theorem layout_seed (i : DFA A) (gs : Groups A) :
    gs.any (Segment.hasSeed i) = true ↔ Slots.Seed (Machines.acc i) (layoutRow gs) := by
  induction gs with
  | nil => simp [Slots.Seed,layoutRow,layoutBlocks]
  | cons g gs ih =>
    rw [List.any_cons,Bool.or_eq_true,ih,segment_seed]
    change (_ ∨ _) ↔ ∃ b ∈ g.blocks ++ (layoutBlocks gs).map (Slots.shift g.width),
      ∀ t, Slots.inside b t → Machines.acc i (payloadAt (g.slots ++ layoutSlots gs) t)
    constructor
    · rintro (⟨b,hb,ht⟩ | ⟨b,hb,ht⟩)
      · refine ⟨b,List.mem_append_left _ hb,?_⟩
        intro t hm
        rw [at_append_left _ _ _ (Nat.lt_of_lt_of_le hm.2 (segBound _ _ hb).2)]
        exact ht t hm
      · refine ⟨Slots.shift g.width b,List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩),?_⟩
        intro t hm
        have ho : g.width ≤ t := by simp [Slots.inside,Slots.shift] at hm; omega
        rw [at_append_right _ _ _ ho]
        apply ht
        simp [Slots.inside,Slots.shift] at hm ⊢
        change b.l ≤ t-g.width ∧ t-g.width < b.r
        omega
    · rintro ⟨b,hb,ht⟩
      rcases List.mem_append.mp hb with hp | hp
      · left
        refine ⟨b,hp,?_⟩
        intro t hm
        have hr := ht t hm
        rwa [at_append_left _ _ _ (Nat.lt_of_lt_of_le hm.2 (segBound _ _ hp).2)] at hr
      · right
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
        refine ⟨d,hd,?_⟩
        intro t hm
        have hr := ht (t+g.width) (by simp [Slots.inside,Slots.shift] at hm ⊢; omega)
        rw [at_append_right _ _ _ (show g.width ≤ t+g.width by omega)] at hr
        simpa [Segment.width] using hr

theorem raw_row_legal (c i : DFA A) (w : List (Letter A)) (h : Machines.acc (lane c i) w) :
    ∃ gs, code (layoutSlots gs) = w ∧ Slots.Legal (Machines.acc i) (layoutRow gs) := by
  obtain ⟨gs,hh,_,hs⟩ := (lane_all_layouts c i w).mp h
  exact ⟨gs,hh,layoutShape gs,(layout_seed i gs).mp hs⟩

#print axioms raw_row_legal
end BC73Raw

namespace BC73Raw
open Slots

theorem blocks_append (xs ys : Groups A) :
    layoutBlocks (xs ++ ys) = layoutBlocks xs ++
      (layoutBlocks ys).map (Slots.shift (layoutSlots xs).length) := by
  induction xs with
  | nil =>
    simp [layoutBlocks, layoutSlots]
    generalize hs : layoutBlocks ys = l
    clear hs
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a
      simp only [List.map_cons,Slots.shift,Nat.add_zero]
      rw [← ih]
  | cons g gs ih =>
    simp only [List.cons_append,layoutBlocks,ih,List.map_append, List.append_assoc]
    congr 2
    simp only [List.map_map,Function.comp_def,Slots.shift]
    apply List.map_congr_left
    intro a ha
    simp [layoutSlots,Segment.width]
    congr 1 <;> (try simp) <;> omega

def gap (f : Nat → Stuff A) (k n : Nat) : Groups A :=
  (List.range n).map (fun j => .outside (f (k+j)))

def blockSegment (f : Nat → Stuff A) (k n : Nat) : Segment A :=
  .block (f k) ((List.range (n-1)).map (fun j => f (k+1+j)))

theorem gap_len (f : Nat → Stuff A) (k n : Nat) : (layoutSlots (gap f k n)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gap,List.range_succ,List.map_append]
    simp only [List.map_singleton]
    simp only [layoutSlots, List.flatMap_append, List.length_append]
    change (layoutSlots (gap f k n)).length + 1 = _
    rw [ih]

theorem gap_blocks (f : Nat → Stuff A) (k n : Nat) : layoutBlocks (gap f k n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gap,List.range_succ,List.map_append,blocks_append]
    simpa [List.map_singleton,layoutBlocks,Segment.blocks,gap] using ih

theorem blockSegment_width (f : Nat → Stuff A) (k n : Nat) (h : 0<n) :
    (blockSegment f k n).width = n := by
  simp [blockSegment,Segment.width,Segment.slots]
  omega

def shiftedBack (k : Nat) (b : Slots.Block) : Slots.Block := ⟨b.l-k,b.r-k⟩

def buildLayout (f : Nat → Stuff A) (k w : Nat) : List Slots.Block → Groups A
  | [] => gap f k (w-k)
  | b::bs =>
      gap f k (b.l-k) ++ blockSegment f b.l (b.r-b.l) :: buildLayout f b.r w bs

def fits (k w : Nat) (bs : List Slots.Block) : Prop :=
  (∀ b ∈ bs, k ≤ b.l ∧ b.l < b.r ∧ b.r ≤ w) ∧ bs.Pairwise (fun b d => b.r ≤ d.l)

theorem fits_tail {k w : Nat} {b : Slots.Block} {bs : List Slots.Block}
    (h : fits k w (b::bs)) : fits b.r w bs := by
  refine ⟨?_,(List.pairwise_cons.mp h.2).2⟩
  intro a ha
  have h1 := h.1 a (List.mem_cons_of_mem _ ha)
  exact ⟨(List.pairwise_cons.mp h.2).1 _ ha,h1.2⟩

theorem build_blocks (f : Nat → Stuff A) (k w : Nat) (bs : List Slots.Block)
    (h : fits k w bs) :
    layoutBlocks (buildLayout f k w bs) = bs.map (shiftedBack k) := by
  induction bs generalizing k with
  | nil => exact gap_blocks _ _ _
  | cons b bs ih =>
    have hb := h.1 b (by simp)
    have len : 0<b.r-b.l := by omega
    simp only [buildLayout,List.map_cons,blocks_append,gap_blocks,List.nil_append,
      layoutBlocks, gap_len, ih b.r (fits_tail h)]
    simp only [blockSegment,Segment.blocks,List.map_append,List.map_singleton]
    have ww : (Segment.block (f b.l) ((List.range (b.r - b.l - 1)).map (fun j => f (b.l+1+j)))).width =
        b.r-b.l := blockSegment_width _ _ _ len
    rw [ww]
    simp only [List.singleton_append,List.cons.injEq,List.map_map,Function.comp_def]
    constructor
    · unfold shiftedBack Slots.shift
      congr 1 <;> (try simp) <;> omega
    · apply List.map_congr_left
      intro a ha
      have hh := (fits_tail h).1 a ha
      unfold shiftedBack Slots.shift
      congr 1 <;> (try simp) <;> omega

theorem build_length (f : Nat → Stuff A) (k w : Nat) (bs : List Slots.Block)
    (h : fits k w bs) :
    (layoutSlots (buildLayout f k w bs)).length = w-k := by
  induction bs generalizing k with
  | nil => exact gap_len _ _ _
  | cons b bs ih =>
    have hb := h.1 b (by simp)
    have len : 0<b.r-b.l := by omega
    simp only [buildLayout,layoutSlots,List.flatMap_append,List.flatMap_cons]
    change (layoutSlots (gap f k (b.l-k)) ++
      ((blockSegment f b.l (b.r-b.l)).slots ++ layoutSlots (buildLayout f b.r w bs))).length = _
    simp only [List.length_append,gap_len,ih b.r (fits_tail h)]
    change (b.l-k) + ((blockSegment f b.l (b.r-b.l)).width + (w-b.r)) = _
    rw [blockSegment_width _ _ _ len]
    omega

#print axioms build_blocks
#print axioms build_length
end BC73Raw

namespace BC73Raw
open Slots

def stuffAt (ss : List (Slot A)) (n : Nat) : Option (Stuff A) := (ss[n]?).map Slot.stuff

theorem gap_slots (f : Nat → Stuff A) (k n : Nat) :
    layoutSlots (gap f k n) = (List.range n).map (fun j => (f (k+j)).withHead .outside) := by
  unfold layoutSlots gap
  simp only [List.flatMap_map,Function.comp_def,Segment.slots]
  induction List.range n with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem gap_stuff (f : Nat → Stuff A) (k n : Nat) (j : Nat) (lt : j<n) :
    stuffAt (layoutSlots (gap f k n)) j = some (f (k+j)) := by
  rw [gap_slots]
  simp [stuffAt, List.getElem?_eq_getElem, lt,Slot.stuff,Stuff.withHead]

theorem section_stuff (f : Nat → Stuff A) (k n : Nat) (j : Nat) (lt : j<n) :
    stuffAt (blockSegment f k n).slots j = some (f (k+j)) := by
  cases j with
  | zero => simp [stuffAt,blockSegment,Segment.slots,Slot.stuff,Stuff.withHead]
  | succ j =>
    have hj : j<n-1 := by omega
    simp [stuffAt,blockSegment,Segment.slots,Slot.stuff,Stuff.withHead,
      List.getElem?_eq_getElem,hj,Nat.add_assoc,Nat.add_comm 1 j]

theorem stuff_left (ss ts : List (Slot A)) (j : Nat) (h : j<ss.length) :
    stuffAt (ss++ts) j = stuffAt ss j := by
  unfold stuffAt
  rw [List.getElem?_append_left h]

theorem stuff_right (ss ts : List (Slot A)) (j : Nat) (h : ss.length≤j) :
    stuffAt (ss++ts) j = stuffAt ts (j-ss.length) := by
  unfold stuffAt
  rw [List.getElem?_append_right h]

theorem build_stuff (f : Nat → Stuff A) (k w : Nat) (bs : List Slots.Block)
    (h : fits k w bs) (j : Nat) (lt : j<w-k) :
    stuffAt (layoutSlots (buildLayout f k w bs)) j = some (f (k+j)) := by
  induction bs generalizing k j with
  | nil => exact gap_stuff f k (w-k) j lt
  | cons b bs ih =>
    obtain ⟨bk,br,bw⟩ := h.1 b (by simp)
    have len : 0<b.r-b.l := by omega
    simp only [buildLayout,layoutSlots,List.flatMap_append,List.flatMap_cons]
    change stuffAt ((layoutSlots (gap f k (b.l-k))) ++
      ((blockSegment f b.l (b.r-b.l)).slots ++ layoutSlots (buildLayout f b.r w bs))) j = _
    by_cases hg : j<b.l-k
    · rw [stuff_left _ _ _ (by simpa [gap_len] using hg)]
      exact gap_stuff _ _ _ _ hg
    · rw [stuff_right _ _ _ (by simpa [gap_len] using Nat.le_of_not_lt hg),gap_len]
      have hbs : (blockSegment f b.l (b.r-b.l)).slots.length = b.r-b.l := blockSegment_width _ _ _ len
      by_cases hs : j-(b.l-k)<b.r-b.l
      · rw [stuff_left _ _ _ (by rwa [hbs]),section_stuff _ _ _ _ hs]
        congr 2
        omega
      · rw [stuff_right _ _ _ (by rw [hbs]; exact Nat.le_of_not_lt hs), hbs,
          ih b.r (fits_tail h) (j - (b.l-k) - (b.r-b.l)) (by omega)]
        congr 2
        omega

theorem stuff_payload {ss : List (Slot A)} {j : Nat} {u : Stuff A}
    (h : stuffAt ss j = some u) :
    payloadAt ss j = u.data := by
  unfold stuffAt at h
  unfold payloadAt
  cases eq : ss[j]? with
  | none => simp [eq] at h
  | some a => simp [eq] at h ⊢
              exact congrArg Stuff.data h

theorem shape_fits (x : Slots.Row C) (h : Shape x) : fits 0 x.width x.blocks :=
  ⟨fun b hb => ⟨Nat.zero_le _, h.1 b hb⟩,h.2⟩

theorem build_row_same (x : Slots.Row (List A)) (h : Shape x) (p : Nat → Nat) :
    let gs := buildLayout (fun j => ⟨x.atSlot j,p j⟩) 0 x.width x.blocks
    (layoutRow gs).width = x.width ∧ (layoutRow gs).blocks = x.blocks ∧
      ∀ j, j<x.width → (layoutRow gs).atSlot j = x.atSlot j := by
  dsimp
  have hl := build_length (fun j => (⟨x.atSlot j,p j⟩ : Stuff A)) 0 x.width x.blocks (shape_fits x h)
  have hb := build_blocks (fun j => (⟨x.atSlot j,p j⟩ : Stuff A)) 0 x.width x.blocks (shape_fits x h)
  refine ⟨by simpa [layoutRow] using hl,?_,?_⟩
  · change layoutBlocks _ = _
    rw [hb]
    have e : x.blocks.map (shiftedBack 0) = x.blocks := by
      generalize x.blocks = l
      induction l with
      | nil => rfl
      | cons b l ih =>
        cases b
        simp only [List.map_cons,shiftedBack,Nat.sub_zero]
        rw [ih]
    exact e
  · intro j hj
    change payloadAt _ j = x.atSlot j
    simpa using stuff_payload (build_stuff (fun j => ⟨x.atSlot j,p j⟩) 0 x.width x.blocks
      (shape_fits x h) j (by simpa using hj))

#print axioms build_stuff
#print axioms build_row_same
end BC73Raw

namespace BC73Raw
open Machines Slots Frames

theorem segment_domain (c : DFA A) (g : Segment A) :
    g.inDomain c = true ↔ ∀ u ∈ g.slots, Machines.acc c u.data := by
  cases g <;> simp [Segment.inDomain,Segment.slots,Stuff.withHead,Machines.acc,List.all_eq_true]

theorem layout_domain (c : DFA A) (gs : Groups A) :
    gs.all (Segment.inDomain c) = true ↔
      ∀ u ∈ layoutSlots gs, Machines.acc c u.data := by
  induction gs with
  | nil => simp [layoutSlots]
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true,segment_domain,ih]
    change (_ ∧ _) ↔ ∀ u ∈ g.slots ++ layoutSlots gs, _
    simp only [List.mem_append]
    constructor
    · rintro ⟨a,b⟩ u (h|h)
      · exact a _ h
      · exact b _ h
    · intro h
      exact ⟨fun u hu => h u (Or.inl hu), fun u hu => h u (Or.inr hu)⟩

theorem payload_getElem {ss : List (Slot A)} {j : Nat} (h : j<ss.length) :
    payloadAt ss j = ss[j].data := by
  simp [payloadAt,List.getElem?_eq_getElem,h]

theorem stuff_getElem {ss : List (Slot A)} {j : Nat} (h : j<ss.length) :
    stuffAt ss j = some ss[j].stuff := by
  simp [stuffAt,List.getElem?_eq_getElem,h]

def packedLayout (x : Frames.Packed (List A)) : Groups A :=
  buildLayout (fun j => ⟨x.body.atSlot j,x.cap j - (x.body.atSlot j).length⟩)
    0 x.body.width x.body.blocks

def packedCode (x : Frames.Packed (List A)) : List (Letter A) := code (layoutSlots (packedLayout x))

theorem packed_caps (x : Frames.Packed (List A)) (h : Shape x.body)
    (good : ∀ j<x.body.width, (x.body.atSlot j).length ≤ x.cap j) :
    ∀ j (ht : j < (layoutSlots (packedLayout x)).length),
      (layoutSlots (packedLayout x))[j].capacity = x.cap j := by
  intro j ht
  have hh := build_row_same x.body h (fun j => x.cap j - (x.body.atSlot j).length)
  have lt : j<x.body.width := by
    rw [← hh.1]; exact ht
  have hs := build_stuff (fun j => (⟨x.body.atSlot j,x.cap j - (x.body.atSlot j).length⟩ : Stuff A))
    0 x.body.width x.body.blocks (shape_fits x.body h) j (by simpa using lt)
  have he := Option.some.inj ((stuff_getElem ht).symm.trans hs)
  have f1 := congrArg Stuff.data he
  have f2 := congrArg Stuff.pads he
  simp [Slot.stuff] at f1 f2
  unfold Slot.capacity
  rw [f1,f2]
  have := good j lt
  omega

theorem packed_raw (c i : DFA A) (x : Frames.Packed (List A))
    (h : Frames.vertex List.length (Machines.acc i) x)
    (dom : ∀ j<x.body.width, Machines.acc c (x.body.atSlot j)) :
    Machines.acc (lane c i) (packedCode x) := by
  apply (lane_layout_ok _ _ _).mpr
  have he := build_row_same x.body h.1.1 (fun j => x.cap j - (x.body.atSlot j).length)
  let gs := packedLayout x
  have hw : (layoutRow gs).width = x.body.width := he.1
  have hb : (layoutRow gs).blocks = x.body.blocks := he.2.1
  have hp : ∀ j, j<x.body.width → (layoutRow gs).atSlot j = x.body.atSlot j := he.2.2
  refine ⟨(layout_domain c gs).mpr ?_,(layout_seed i gs).mpr ?_⟩
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hu
    rw [← payload_getElem hj]
    change Machines.acc c ((layoutRow gs).atSlot j)
    have lt : j<x.body.width := by rw [← hw]; exact hj
    rw [hp j lt]
    exact dom j lt
  · obtain ⟨b,hm,hi⟩ := h.1.2
    refine ⟨b,hb.symm ▸ hm,?_⟩
    intro j hj
    rw [hp j (Nat.lt_of_lt_of_le hj.2 (h.1.1.1 b hm).2)]
    exact hi j hj

theorem packed_alignment (x y : Frames.Packed (List A))
    (hx : Shape x.body) (hy : Shape y.body) (we : x.body.width=y.body.width)
    (gx : ∀ j<x.body.width, (x.body.atSlot j).length ≤ x.cap j)
    (gy : ∀ j<y.body.width, (y.body.atSlot j).length ≤ y.cap j)
    (cap : ∀ j<x.body.width, x.cap j = y.cap j) :
    (layoutSlots (packedLayout x)).map Slot.capacity =
      (layoutSlots (packedLayout y)).map Slot.capacity := by
  have wx : (layoutSlots (packedLayout x)).length = x.body.width := (build_row_same x.body hx _).1
  have wy : (layoutSlots (packedLayout y)).length = y.body.width := (build_row_same y.body hy _).1
  refine List.ext_getElem (by simpa [wx,wy]) ?_
  intro j jx jy
  rw [List.getElem_map,List.getElem_map,packed_caps x hx gx,packed_caps y hy gy]
  exact cap j (by simpa [wx] using jx)

#print axioms packed_raw
#print axioms packed_alignment

end BC73Raw
