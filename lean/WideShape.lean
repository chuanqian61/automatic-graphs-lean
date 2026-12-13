import WideBinary
import JCat
namespace WideBinary
open Machines FixedBlocks FixedSource A07Standard PrimWire PrimDFA RawAssembly JRealized
open ForestWalk (Path NoTurn TreeLike)
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))

theorem dag_realized (d : DFA (Pair Q)) : Realized (Machines.prod a a) (dag S a d) := by
  let A := Machines.prod a a
  exact catR _ (catR _ (fixedR _ _) (wordR A (WideBinary.stem S)
    (stem_code S (alphabetIndex A)))) (fixedR _ _)

theorem functional (b : ℕ) (x y z : List Bool) (h : D S a b x y) (k : D S a b x z) : y=z := by
  obtain ⟨u,v,hu,rfl,rfl⟩ := h
  obtain ⟨w,t,hw,e,rfl⟩ := k
  obtain rfl := encode_injective _ _ _ e
  exact congrArg (encode (binaryCode a)) (allFunctional _ _ _ ⟨b,hu⟩ ⟨b,hw⟩)

theorem same {b : ℕ} {x y : List Bool} (h : D S a b x y) : x.length=y.length := by
  obtain ⟨u,v,h,rfl,rfl⟩ := h
  rw [encode_length,encode_length,allLength (show allRaw S u v from ⟨b,h⟩)]

def height := transportColor a (grade S a) 0

theorem unit (b : ℕ) (x y : List Bool) (h : D S a b x y) : height S a x = height S a y + 1 := by
  obtain ⟨u,v,h,rfl,rfl⟩ := h
  rw [height,transportColor_on_vertex,transportColor_on_vertex]
  exact allGrade S a _ _ ⟨b,h⟩

theorem small (x : List Bool) : height S a x ≤ x.length.log2 := by
  by_cases h : acc (V a) x
  · obtain ⟨u,_,rfl⟩ := (binary_vertex_image ..).mp h
    rw [height,transportColor_on_vertex,encode_length]
    apply Nat.le_trans (gradeBound S a u)
    have hl := Nat.le_mul_of_pos_right u.length (binaryCode a).pos
    by_cases hz : u.length=0
    · simp [hz]
    · exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le hz) hl)
  · have he : decodeWord a binaryAlphabet (binaryCode a) x = none := by
      cases hdec : decodeWord a binaryAlphabet (binaryCode a) x with
      | none => rfl
      | some u =>
        have hx := (decodeWord_correct ..).mp hdec
        exact (h ((binary_vertex_image ..).mpr ⟨u,rfl,hx⟩)).elim
    simp [height,transportColor,he]

theorem like (b : ℕ) : TreeLike (Adj S a b) :=
  RevTape.unit_tree (height S a) (functional S a b) (unit S a b)

theorem pathLen {b : ℕ} {p : ℕ → List Bool} {k : ℕ} (h : Path (Adj S a b) p k) :
    (p k).length=(p 0).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih (fun i hi => h i (by omega))
    rcases h k (Nat.lt_succ_self k) with e|e
    · exact (same S a e).symm.trans hk
    · exact (same S a e).trans hk

theorem shortPath {b : ℕ} {p : ℕ → List Bool} {k : ℕ} (h : Path (Adj S a b) p k)
    (hc : NoTurn p k) : k ≤ 2*(p 0).length.log2 := by
  obtain ⟨t,ht,hd,hu⟩ := RevTape.unit_pieces (height S a) (functional S a b) (unit S a b) h hc
  have h1 := small S a (p 0)
  have h2 := small S a (p k)
  rw [pathLen S a h] at h2
  have h3 := hd t (Nat.le_refl _)
  have h4 := hu k ht (Nat.le_refl _)
  omega

def Shape (E : List Bool → List Bool → Prop) : Prop :=
  (∃ D : List Bool → List Bool → Prop, (∀ x y z, D x y → D x z → y=z) ∧
      ∀ x y, E x y ↔ D x y ∨ D y x) ∧
  TreeLike E ∧ (∀ x y, E x y → x.length=y.length) ∧
  (∀ n, PortsRC.diameterAtMost E n (2*n.log2)) ∧
  (∀ x : List Bool, ∃ xs : List (List Bool), ∀ p k, Path E p k → p 0=x → p k ∈ xs)

theorem shape (b : ℕ) : Shape (Adj S a b) := by
  refine ⟨⟨_,functional S a b,fun _ _ => Iff.rfl⟩,like S a b,?_,?_,?_⟩
  · intro x y h
    exact h.elim (same S a) (fun he => (same S a he).symm)
  · intro n p k hp hn
    obtain ⟨r,m,hr,h0,h1,hc⟩ := PortsRC.simplify_path hp
    exact ⟨r,m,hr,h0,h1,by rw [←hn,h0];exact shortPath S a hr hc⟩
  · intro x
    refine ⟨words Machines.boolTable x.length,?_⟩
    intro p k hp he
    exact words_complete _ _ _ (by rw [pathLen S a hp,he])

variable (q : Table (FoldedTape.State Q)) (g : Table (FoldedTape.Cell TapeAlphabet))
theorem simple (b : ℕ) : WirePromise.simple (V a) (NoPadding.rejectPads (E S a q g b)) := by
  refine ⟨fun x hx h => (like S a b).loopless x ((encoded S a q g b _ _).mp ⟨hx,hx,h⟩),?_⟩
  intro x y hx hy h
  have he := (encoded S a q g b _ _).mp ⟨hx,hy,h⟩
  have hf : Adj S a b y x := Or.symm he
  exact ⟨(shape S a b).2.2.1 _ _ he,((encoded S a q g b _ _).mpr hf).2.2⟩

theorem parsedShape (b : ℕ) {e : Flat}
    (he : extracted (V a) (E S a q g b) e) :
    ∃ p, NatCodec.interpretGraph (WireC2.graphId (V a) e)=some p ∧
      Shape (fun x y => acc (SerializedReductions.edge p) (zipPad x y)) := by
  let p : SerializedReductions.GraphImage := ⟨serializeDFA Machines.boolTable (V a),asImage e⟩
  refine ⟨p,NatCodec.graph_index_correct p,?_⟩
  have eq : (fun x y => acc (SerializedReductions.edge p) (zipPad x y)) = Adj S a b :=
    funext fun x => funext fun y => propext ((he x y).trans (encoded S a q g b x y))
  rw [eq]
  exact shape S a b

#print axioms dag_realized
#print axioms parsedShape
end WideBinary
