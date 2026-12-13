import RawGraph
import TapePatterns

namespace BC73Raw
open Machines Slots Frames

theorem source_pad (u v : List A) : sourceConv u v = Machines.zipPad u v := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp [sourceConv,Machines.zipPad]
    | cons a vs ih => simp [sourceConv,Machines.zipPad,← ih]
  | cons a us ih =>
    cases v with
    | nil =>
      simpa only [sourceConv, Machines.zipPad, List.map_cons, ← source_empty_right] using
        congrArg ((some a,none) :: ·) (ih [])
    | cons b vs => simp [sourceConv,Machines.zipPad,ih]

theorem source_overlap (u v : List A) : sourceConv u v = RawOverlap.logicalConv u v :=
  (source_pad u v).trans (TapePatterns.logicalConv_eq u v).symm

theorem tape_start_pred (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (w : List (TapePatterns.Symbol Q G)) :
    srcI (TapePatterns.configDFA q g) (TapePatterns.startDFA q g m) w ↔
      w = Tape.encode (Tape.start m) := by
  unfold srcI
  rw [TapePatterns.start_word,TapePatterns.configuration_word]
  exact ⟨And.right,fun h => ⟨⟨_,h⟩,h⟩⟩

theorem tape_step_pred (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (u v : List (TapePatterns.Symbol Q G)) :
    srcR (TapePatterns.configDFA q g) (TapePatterns.stepDFA q g m) u v ↔
      ∃ x y, u=Tape.encode x ∧ v=Tape.encode y ∧ Tape.next m x=some y := by
  unfold srcR rr
  rw [source_overlap,TapePatterns.source_step_iff]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨x,y,hu,hv,h⟩
    exact ⟨(TapePatterns.configuration_word ..).mpr ⟨x,hu⟩,
      (TapePatterns.configuration_word ..).mpr ⟨y,hv⟩,x,y,hu,hv,h⟩

def decodeTape (m : Tape.Machine Q G) (w : List (TapePatterns.Symbol Q G)) : Tape.Config Q G :=
  (Tape.decodeAux [] w).getD (Tape.start m)

theorem decode_tape_enc (m : Tape.Machine Q G) (x : Tape.Config Q G) :
    decodeTape m (Tape.encode x)=x := by
  unfold decodeTape
  rw [Tape.recover]
  rfl

theorem walks_from_Tape (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (n : Nat) :
    Slots.Walk (srcI (TapePatterns.configDFA q g) (TapePatterns.startDFA q g m))
      (srcR (TapePatterns.configDFA q g) (TapePatterns.stepDFA q g m)) n ↔
    Slots.Walk (· = Tape.start m) (Frames.step (Tape.next m)) n := by
  constructor
  · rintro ⟨f,hi,hs⟩
    refine ⟨decodeTape m ∘ f,?_,?_⟩
    · change decodeTape m (f 0) = _
      rw [(tape_start_pred ..).mp hi, decode_tape_enc]
    · intro j hj
      obtain ⟨x,y,hx,hy,he⟩ := (tape_step_pred ..).mp (hs j hj)
      change Tape.next m (decodeTape m (f j)) = some (decodeTape m (f (j+1)))
      rwa [hx,hy,decode_tape_enc,decode_tape_enc]
  · rintro ⟨f,hi,hs⟩
    refine ⟨Tape.encode ∘ f,(tape_start_pred ..).mpr (congrArg Tape.encode hi),?_⟩
    intro j hj
    exact (tape_step_pred ..).mpr ⟨f j,f (j+1),rfl,rfl,hs j hj⟩

abbrev rawTapeD (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :=
  lane (TapePatterns.configDFA q g) (TapePatterns.startDFA q g m)

abbrev rawTapeE (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :=
  symmetrize (TapePatterns.configDFA q g) (TapePatterns.startDFA q g m) (TapePatterns.stepDFA q g m)

theorem bc73_raw_tape_size (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (n : Nat) :
    RawClique (TapePatterns.configDFA q g) (TapePatterns.startDFA q g m) (TapePatterns.stepDFA q g m) (n+1) ↔
      Frames.run (Tape.next m) (Tape.start m) n ≠ none :=
  (bc73_raw_exact _ _ _ _).trans ((walks_from_Tape q g m n).trans
    ((Transfer.trace_iff _ _ _).trans (Frames.operational _ _ _)))

theorem bc73_raw_tape_halts (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    RawBounded (TapePatterns.configDFA q g) (TapePatterns.startDFA q g m) (TapePatterns.stepDFA q g m) ↔
      ∃ n, Frames.run (Tape.next m) (Tape.start m) n = none := by
  rw [bc73_raw_bounded]
  refine exists_congr fun n => ?_
  rw [walks_from_Tape q g m n,Transfer.trace_iff,Frames.operational]
  exact ⟨Classical.byContradiction,fun h hn => hn h⟩

#print axioms bc73_raw_tape_size
#print axioms bc73_raw_tape_halts

end BC73Raw

namespace BC73Raw
open Machines FixedBlocks

def letterAlphabet (a : Table A) : Table (Letter A) :=
  let _ := a.eq
  ⟨Letter.pad :: headTable.values.map Letter.mark ++ a.values.map Letter.data,
    fun x => by
      cases x with
      | pad => simp
      | mark h => exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨h,headTable.all h,rfl⟩))
      | data x => exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨x,a.all x,rfl⟩)),
    inferInstance⟩

def BinaryClique (a : Table (Letter A)) (c i : DFA A)
    (d : DFA (Option A × Option A)) (n : Nat) :=
  ∃ xs : List (List Bool), xs.length=n ∧
    (∀ x ∈ xs, Machines.acc (binaryD a (lane c i)) x) ∧
      xs.Pairwise (sameLengthEdge (binaryE a (symmetrize c i d)))

def BinaryBounded (a : Table (Letter A)) (c i : DFA A)
    (d : DFA (Option A × Option A)) :=
  ∃ k, ∀ n, BinaryClique a c i d n → n≤k

theorem cliques_binary (a : Table (Letter A)) (c i : DFA A)
    (d : DFA (Option A × Option A)) (n : Nat) :
    BinaryClique a c i d n ↔ RawClique c i d n := by
  classical
  constructor
  · rintro ⟨xs,hl,vs,es⟩
    let get : List Bool → List (Letter A) := fun x =>
      if h : Machines.acc (binaryD a (lane c i)) x then
        Classical.choose ((binary_vertex_image a (lane c i) x).mp h)
      else []
    have getOK (x : List Bool) (h : Machines.acc (binaryD a (lane c i)) x) :
        Machines.acc (lane c i) (get x) ∧ x = encode (binaryCode a) (get x) := by
      simp only [get,dif_pos h]
      exact Classical.choose_spec ((binary_vertex_image a (lane c i) x).mp h)
    refine ⟨xs.map get,by simpa,?_,?_⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact (getOK u (vs u hu)).1
    · rw [List.pairwise_map]
      refine es.imp_of_mem ?_
      intro x y hx hy hxy
      rw [(getOK x (vs x hx)).2, (getOK y (vs y hy)).2] at hxy
      exact (compiled_same_length_edge a binaryAlphabet (binaryCode a) (symmetrize c i d) _ _).mp hxy
  · rintro ⟨xs,hl,vs,es⟩
    refine ⟨xs.map (encode (binaryCode a)),by simpa,?_,?_⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact (compiled_on_encoding ..).mpr (vs u hu)
    · rw [List.pairwise_map]
      exact es.imp (fun {x y} => (compiled_same_length_edge a binaryAlphabet (binaryCode a) _ x y).mpr)

def tapeBinaryD (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : DFA Bool :=
  binaryD (letterAlphabet (TapePatterns.symbolAlphabet q g)) (rawTapeD q g m)

def tapeBinaryE (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : DFA (Bool × Bool) :=
  binaryE (letterAlphabet (TapePatterns.symbolAlphabet q g)) (rawTapeE q g m)

theorem bc73_binary_tape_size (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (n : Nat) :
    (∃ xs : List (List Bool), xs.length=n+1 ∧
      (∀ x ∈ xs, Machines.acc (tapeBinaryD q g m) x) ∧
        xs.Pairwise (sameLengthEdge (tapeBinaryE q g m))) ↔
      Frames.run (Tape.next m) (Tape.start m) n ≠ none :=
  (cliques_binary ..).trans (bc73_raw_tape_size q g m n)

theorem bc73_binary_tape_halts (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    (∃ k, ∀ n, (∃ xs : List (List Bool), xs.length=n ∧
      (∀ x ∈ xs, Machines.acc (tapeBinaryD q g m) x) ∧
        xs.Pairwise (sameLengthEdge (tapeBinaryE q g m))) → n≤k) ↔
    ∃ n, Frames.run (Tape.next m) (Tape.start m) n = none := by
  change BinaryBounded .. ↔ _
  simp only [BinaryBounded,cliques_binary]
  exact bc73_raw_tape_halts q g m

theorem binary_no_loop (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (x : List Bool) (hx : Machines.acc (tapeBinaryD q g m) x) :
    ¬ sameLengthEdge (tapeBinaryE q g m) x x := by
  obtain ⟨y,_,rfl⟩ := (binary_vertex_image ..).mp hx
  intro h
  have e := (compiled_same_length_edge ..).mp h
  exact raw_no_loop _ _ _ _ e

#print axioms cliques_binary
#print axioms bc73_binary_tape_size
#print axioms bc73_binary_tape_halts
#print axioms binary_no_loop

end BC73Raw
