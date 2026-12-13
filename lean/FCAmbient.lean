import FCGuardAudit
import FCRawIso

namespace FCAmbient
open FCUniversal FCSlotDFA FCWordDFA FCRawSwitch FCSegments Machines
variable {A Q G : Type} (D : FCKey.Setup A Q G)

theorem same_rev {x y : List (Symbol A Q G)} (h : Same (atlas D) x y) :
    Same (atlas D) y x := by
  have he := same D x y h
  have hp : ((y.zip x).map fun p => (p.1.1,p.2.1)) = (readKey y).zip (readKey x) :=
    BC73Raw.map_zip_pair Prod.fst Prod.fst y x
  refine ⟨h.1.symm,?_⟩
  simp only [atlas,FCKey.input,FCTapeAdapter.source,RawScanners.preMap_ok,hp]
  exact (FCRawSwitch.eq_ok (FCKey.alphabet D.a) _ _ (by rw [he])).mpr he.symm

def swap {B : Type} (w : Duo B) := w.map Prod.swap
@[simp] theorem swap_l {B : Type} (w : Duo B) : left (swap w) = right w := by
  rw [swap,left,List.map_map]; rfl
@[simp] theorem swap_r {B : Type} (w : Duo B) : right (swap w) = left w := by
  rw [swap,right,List.map_map]; rfl

theorem pass_rev (w : Duo (Symbol A Q G)) (h : Pass (atlas D) eligible w) :
    Pass (atlas D) eligible (swap w) := by
  simp only [Pass,swap_l,swap_r]
  refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
  rcases h.2.2.2 with he|he
  · exact Or.inl he.symm
  · exact Or.inr ⟨same_rev D he.1,he.2.symm⟩

theorem rev {x y : Raw (Symbol A Q G)} (h : IsEdge (atlas D) eligible x y) :
    IsEdge (atlas D) eligible y x := by
  obtain ⟨ws,rfl,rfl,hn,hp,hc⟩ := h
  refine ⟨ws.map swap,?_,?_,by simpa using hn,?_,?_⟩
  · simp [List.map_map,Function.comp_def]
  · simp [List.map_map,Function.comp_def]
  · intro w hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    exact pass_rev D _ (hp _ hs)
  · have hd : differs (atlas D) ∘ swap = differs (atlas D) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      rw [Function.comp_apply,differs_iff,differs_iff,swap_l,swap_r,ne_comm]
    rw [List.filter_map,List.length_map,hd]
    exact hc

theorem no_loop (x : Raw (Symbol A Q G)) : ¬ IsEdge (atlas D) eligible x x := by
  rintro ⟨ws,hl,hr,hn,hp,_⟩
  have he := FCDisplay.encode_unique (hl.symm.trans hr)
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil ws hn
  exact (hp w hw).2.2.1 (congrArg tags (List.map_inj_left.mp he w hw))

def ambient (x y : List Bool) :=
  acc (FCRawIso.binary (atlas D) eligible).2 (zipPad x y)

def enc (u : Raw (Symbol A Q G)) := FixedBlocks.encode (FixedBlocks.binaryCode (letters (atlas D))) u

theorem exact (x y : List Bool) :
    ambient D x y ↔ ∃ u v, enc D u = x ∧ enc D v = y ∧ IsEdge (atlas D) eligible u v := by
  constructor
  · intro h
    obtain ⟨hl,he⟩ := (NoPadding.padded_accept _ x y).mp h
    obtain ⟨zs,hz,ha⟩ := (FixedBlocks.compiler_correct ..).mp he
    let a := zs.map Prod.fst
    let b := zs.map Prod.snd
    have hab : a.length = b.length := by simp [a,b]
    have hs : zs = a.zip b := List.zip_of_prod rfl rfl
    have hw := (FCRawIso.edge_raw eligible a b).mp ⟨hab,hs ▸ ha⟩
    refine ⟨a,b,?_,?_,hw⟩
    · rw [hs,←FixedBlocks.zip_encode _ _ _ hab] at hz
      have hh := congrArg (List.map Prod.fst) hz
      rw [List.map_fst_zip hl.le,List.map_fst_zip (by simp [FixedBlocks.encode_length,hab])] at hh
      exact hh.symm
    · rw [hs,←FixedBlocks.zip_encode _ _ _ hab] at hz
      have hh := congrArg (List.map Prod.snd) hz
      rw [List.map_snd_zip hl.symm.le,List.map_snd_zip (by simp [FixedBlocks.encode_length,hab])] at hh
      exact hh.symm
  · rintro ⟨u,v,rfl,rfl,h⟩
    exact (NoPadding.padded_accept ..).mpr ((FixedBlocks.compiled_same_length_edge ..).mpr
      ((FCRawIso.edge_raw ..).mpr h))

theorem simple : (∀ x, ¬ ambient D x x) ∧ (∀ x y, ambient D x y → ambient D y x) := by
  constructor
  · intro x h
    obtain ⟨u,v,hu,hv,h⟩ := (exact D _ _).mp h
    obtain rfl := FixedBlocks.encode_injective _ _ _ (hu.trans hv.symm)
    exact no_loop D _ h
  · intro x y h
    obtain ⟨u,v,hu,hv,h⟩ := (exact D _ _).mp h
    exact (exact D _ _).mpr ⟨v,u,hv,hu,rev D h⟩

theorem parameter_independent (s : List A) : ambient {D with s:=s} = ambient D := rfl

theorem common (s : List A) (p : List ℕ) (x y : List Bool) :
    acc (SerializedReductions.edge (FCBinary.image (letters (atlas {D with s:=s}))
      (family {D with s:=s}) (relation {D with s:=s}) p)) (zipPad x y) ↔ ambient D x y :=
  FCBinary.edge_exact ..

open FCGirth
theorem ambient_length (x y : List Bool) (h : ambient D x y) :
    x.length = y.length := ((NoPadding.padded_accept _ x y).mp h).1

theorem walk_length {n : ℕ} {x y : List Bool} (w : Walk (ambient D) n x y) :
    x.length = y.length := by
  induction w with
  | nil => rfl
  | step _ h ih => exact ih.trans (ambient_length D _ _ h)

theorem finite_component (x : List Bool) :
    {y | ∃ n, Nonempty (Walk (ambient D) n x y)}.Finite := by
  let C := {y | ∃ n, Nonempty (Walk (ambient D) n x y)}
  have eq (y : C) : x.length = y.val.length := by
    obtain ⟨n,⟨h⟩⟩ := y.property
    exact walk_length D h
  let b : C → (Fin x.length → Bool) :=
    fun y i => y.val.get (Fin.cast (eq y) i)
  have hi : Function.Injective b := by
    intro y z h
    apply Subtype.ext
    apply List.ext_getElem ((eq y).symm.trans (eq z))
    intro i hy hz
    exact congrFun h ⟨i,(eq y).symm ▸ hy⟩
  exact Set.finite_coe_iff.mp (Finite.of_injective b hi)

#print axioms exact
#print axioms simple
#print axioms common
#print axioms finite_component
end FCAmbient
