import BC73Tape
import Enumeration

namespace BC73Raw
open Machines Slots Transfer

def Dir (c i : DFA A) (d : DFA (Option A × Option A)) (x y : List (Letter A)) :=
  x.length=y.length ∧ Machines.acc (directed c i d) (x.zip y)

theorem chain_snoc {R : B → B → Prop} (ys : List B) (x y : B)
    (h : Slots.chain R (ys++[x])) (hxy : R x y) :
    Slots.chain R (ys++[x,y]) := by
  induction ys with
  | nil => exact ⟨hxy,trivial⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨h.1,ih h.2⟩
    | cons u us => exact ⟨h.1,ih h.2⟩

theorem layer_dirs (c i : DFA A) (d : DFA (Option A × Option A)) (n : Nat) (x : List (Letter A))
    (h : Machines.meaning (lane c i) (directed c i d) (layerCode n) x) :
    ∃ ys : List (List (Letter A)), ys.length=n ∧
      (∀ a ∈ ys++[x], acc (lane c i) a) ∧ Slots.chain (Dir c i d) (ys++[x]) := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,by simpa, trivial⟩
  | succ n ih =>
    obtain ⟨vx,y,he,hy,edge⟩ := h
    obtain ⟨ys,hylen,hvalid,hchain⟩ := ih y hy
    refine ⟨ys++[y], by simp [hylen],?_,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with hm|hm
      · exact hvalid _ hm
      · simp at hm
        rwa [hm]
    · simpa [List.append_assoc] using chain_snoc ys y x hchain ⟨he,edge⟩

theorem map_chain {R : B → B → Prop} {S : C → C → Prop} (x : List B) (f : B → C)
    (h : Slots.chain R x) (hh : ∀ u ∈ x, ∀ v ∈ x, R u v → S (f u) (f v)) :
    Slots.chain S (x.map f) := by
  induction x with
  | nil => trivial
  | cons u l ih =>
    cases l with
    | nil => trivial
    | cons v us =>
      exact ⟨hh u (by simp) v (by simp) h.1,
        ih h.2 (fun x hx y hy h' => hh x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h')⟩

theorem chain_walk {I : B → Prop} {R : B → B → Prop}
    (l : List (Slots.Row B)) (n : Nat) (e : l.length=n+1)
    (v : ∀ a ∈ l, Legal I a) (h : Slots.chain (Slots.Links R) l) : Walk I R n := by
  cases l with
  | nil => simp at e
  | cons a l =>
    obtain ⟨sa,b,hb,seed⟩ := v a (by simp)
    have tz : l.length = n := by simp at e; omega
    have hv := fun x hx => v x (List.mem_cons_of_mem _ hx)
    have hl : Slots.chain (Links R) l := by
      cases l
      · trivial
      · exact h.2
    obtain ⟨t,ht,f,hf,hw⟩ := Slots.extract hv hl a b hb sa h
    exact ⟨f,hf.symm ▸ seed t ht,fun j hj => hw j (by rwa [tz])⟩

theorem dir_sound (c i : DFA A) (d : DFA (Option A × Option A)) (gs ts : Groups A)
    (vg : gs.all (Segment.inDomain c) = true) (vt : ts.all (Segment.inDomain c) = true)
    (e : Dir c i d (code (layoutSlots gs)) (code (layoutSlots ts))) :
    Links (srcR c d) (layoutRow gs) (layoutRow ts) := by
  have el := raw_dir_sound c i d gs ts e.1 e.2
  refine ⟨el.1,?_⟩
  intro b hb
  obtain ⟨a,ha,al,ar,hspan,H⟩ := el.2 b hb
  refine ⟨a,ha,al,ar,hspan,?_⟩
  intro t ht
  have tw : t<(layoutRow ts).width := Nat.lt_of_lt_of_le ht.2 ((layoutShape ts).1 a ha).2
  exact ⟨domain_slots c gs vg t (el.1.symm ▸ tw),domain_slots c ts vt t tw,H t ht⟩

theorem layer_walk (c i : DFA A) (d : DFA (Option A × Option A)) (n : Nat) (x : List (Letter A))
    (h : Machines.meaning (lane c i) (directed c i d) (layerCode n) x) :
    Slots.Walk (srcI c i) (srcR c d) n := by
  classical
  obtain ⟨ys,len,vs,es⟩ := layer_dirs c i d n x h
  let get : List (Letter A) → Groups A := fun x =>
    if e : Machines.acc (lane c i) x then Classical.choose ((lane_all_layouts c i x).mp e) else []
  have getOK (x : List (Letter A)) (e : Machines.acc (lane c i) x) :
      code (layoutSlots (get x)) = x ∧ (get x).all (Segment.inDomain c) = true ∧
        (get x).any (Segment.hasSeed i) = true := by
    simp only [get,dif_pos e]
    exact Classical.choose_spec ((lane_all_layouts c i x).mp e)
  refine chain_walk ((ys++[x]).map (layoutRow ∘ get)) n (by simp [len]) ?_ ?_
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact raw_vertex_sound c i _ (getOK u (vs u hu)).2.1 (getOK u (vs u hu)).2.2
  · apply map_chain _ _ es
    intro x hx y hy exy
    obtain ⟨a,h1,_⟩ := getOK x (vs x hx)
    obtain ⟨b,h2,_⟩ := getOK y (vs y hy)
    exact dir_sound c i d _ _ h1 h2 (by simpa [a,b] using exy)

theorem no_walk_regular (c i : DFA A) (d : DFA (Option A × Option A)) (a : Table (Letter A))
    (n : Nat) (hn : ¬ Slots.Walk (srcI c i) (srcR c d) n) :
    FixedBlocks.RegularFamily (lane c i) (symmetrize c i d) n := by
  refine ⟨fun k => Machines.compile a (lane c i) (directed c i d) (colorCode k),?_ ,?_⟩
  · intro x hx
    exact Machines.covers_classes a _ _ n x hx (fun h => hn (layer_walk c i d n x h))
  · intro k _ x y hx hy hcx hcy he
    rcases (symmetrize_ok _ _ _ _ _).mp he.2 with ed | ed
    · exact Machines.no_tie a _ _ k x y hcx hcy hy he.1 ed
    · exact Machines.no_tie a _ _ k y x hcy hcx hx he.1.symm ed

theorem bc73_binary_tape_regular (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (n : Nat) (stop : Frames.run (Tape.next m) (Tape.start m) n = none) :
    FixedBlocks.RegularFamily (tapeBinaryD q g m) (tapeBinaryE q g m) n := by
  let a := letterAlphabet (TapePatterns.symbolAlphabet q g)
  apply (FixedBlocks.binary_regular_family a (rawTapeD q g m) (rawTapeE q g m) n).mpr
  apply no_walk_regular _ _ _ a
  intro h
  exact ((Frames.operational _ _ _).mp ((Transfer.trace_iff _ _ _).mp ((walks_from_Tape q g m n).mp h))) stop

#print axioms bc73_binary_tape_regular
end BC73Raw

namespace BC73Raw
open Machines FixedBlocks

def Proper (v : DFA A) (e : DFA (A × A)) {k : Nat} (f : List A → Fin k) :=
  ∀ x y, Machines.acc v x → Machines.acc v y → sameLengthEdge e x y → f x ≠ f y

theorem palette_from_family (v : DFA A) (e : DFA (A × A)) (n : Nat) (H : RegularFamily v e n) :
    ∃ f : List A → Fin (n+1), Proper v e f := by
  classical
  obtain ⟨colors,cover,indep⟩ := H
  let f : List A → Fin (n+1) := fun x =>
    if h : Machines.acc v x then ⟨Classical.choose (cover x h),
      Nat.lt.step (Classical.choose_spec (cover x h)).1⟩ else 0
  refine ⟨f,?_⟩
  intro x y vx vy xy h
  have he := congrArg Fin.val h
  simp only [f,dif_pos vx,dif_pos vy] at he
  obtain ⟨hlt,hx⟩ := Classical.choose_spec (cover x vx)
  obtain ⟨_,hy⟩ := Classical.choose_spec (cover y vy)
  rw [← he] at hy
  exact indep _ hlt _ _ vx vy hx hy xy

theorem palette_bounds (v : DFA A) (e : DFA (A × A)) (k : Nat)
    (f : List A → Fin k) (h : Proper v e f) (xs : List (List A))
    (vs : ∀ x ∈ xs, Machines.acc v x) (es : xs.Pairwise (sameLengthEdge e)) : xs.length≤k := by
  classical
  have hp : (xs.map f).Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    exact es.imp_of_mem (fun {x y} hx hy e => h x y (vs x hx) (vs y hy) e)
  have hl := Checks.pigeonBound (l := xs.map f) (p := (finTable k).values)
    hp
    (fun x _ => (finTable k).all x)
  simpa [finTable] using hl

theorem bc73_binary_tape_ordinary_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    (∃ k, ∃ f : List Bool → Fin k, Proper (tapeBinaryD q g m) (tapeBinaryE q g m) f) ↔
      ∃ n, Frames.run (Tape.next m) (Tape.start m) n = none := by
  constructor
  · rintro ⟨k,f,hf⟩
    exact (bc73_binary_tape_halts ..).mp
      ⟨k,fun n ⟨xs,hl,vs,es⟩ => hl ▸ palette_bounds _ _ _ f hf xs vs es⟩
  · rintro ⟨n,h⟩
    obtain ⟨f,hf⟩ := palette_from_family _ _ _ (bc73_binary_tape_regular q g m n h)
    exact ⟨n+1,f,hf⟩

theorem bc73_binary_tape_regular_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    (∃ n, RegularFamily (tapeBinaryD q g m) (tapeBinaryE q g m) n) ↔
      ∃ n, Frames.run (Tape.next m) (Tape.start m) n = none := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨f,hf⟩ := palette_from_family _ _ n h
    exact (bc73_binary_tape_ordinary_iff ..).mp ⟨n+1,f,hf⟩
  · rintro ⟨n,h⟩
    exact ⟨n,bc73_binary_tape_regular q g m n h⟩

#print axioms bc73_binary_tape_regular_iff
#print axioms bc73_binary_tape_ordinary_iff
end BC73Raw
