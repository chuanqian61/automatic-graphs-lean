import FCDisplay

namespace FCRawIso
open Machines FixedBlocks FCSwitch FCRawSwitch FCSlotDFA FCDisplay FCWordDFA
variable {A : Type} {D : Source A} {L : Library} (e : A → Bool) (P : Presentation D L) (T : FCMark.Track e P)

theorem domain (x y : Raw A) (h : IsEdge D e x y) : IsVertex D e x ∧ IsVertex D e y := by
  obtain ⟨ws,rfl,rfl,hn,hp,_⟩ := h
  constructor
  · refine ⟨_,rfl,by simpa using hn,?_⟩
    intro s hs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact (hp _ hw).1
  · refine ⟨_,rfl,by simpa using hn,?_⟩
    intro s hs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact (hp _ hw).2.1

def rawEdge (D : Source A) (e : A → Bool) :=
  conj (TapePatterns.allBy (@aligned (Cell A)))
    (RawScanners.preMap (FCSegments.build (passDFA D e) (changed D) true) pack)

theorem edge_raw (x y : Raw A) :
    sameLengthEdge (rawEdge D e) x y ↔ IsEdge D e x y := by
  rw [←edge_exact,images,serialize_recognizes,edge,NoPadding.padded_accept]
  rfl

theorem vertex_raw (x : Raw A) : acc (dom D e) x ↔ IsVertex D e x := by
  rw [←vertex_exact,images,serialize_recognizes]

def binary (D : Source A) (e : A → Bool) :=
  (binaryD (letters D) (dom D e),NoPadding.rejectPads (binaryE (letters D) (rawEdge D e)))

def images (D : Source A) (e : A → Bool) :=
  (serializeDFA boolTable (binary D e).1,
  serializeDFA (Machines.prod (Machines.optionTable boolTable) (Machines.optionTable boolTable))
    (binary D e).2)

def bits (x : Point L) := encode (binaryCode (letters D)) (display e P T x)

theorem injective : Function.Injective (bits e P T) := by
  intro x y h
  exact unique e P T (encode_injective _ _ _ h)

theorem binary_domain (x : List Bool) :
    acc (binary D e).1 x ↔ ∃ p, bits e P T p = x := by
  simp only [binary,binaryD,compiler_correct,vertex_raw,listed e P T]
  constructor
  · rintro ⟨_,rfl,p,rfl⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,rfl,p,rfl⟩

theorem binary_edges (p q : Point L) :
    acc (binary D e).2 (zipPad (bits e P T p) (bits e P T q)) ↔ Full L p q := by
  exact (NoPadding.padded_accept ..).trans ((compiled_same_length_edge ..).trans
    ((edge_raw ..).trans (edges e P T p q)))

theorem binary_total (x y : List Bool) :
    acc (binary D e).2 (zipPad x y) ↔
    ∃ p q, bits e P T p = x ∧ bits e P T q = y ∧ Full L p q := by
  constructor
  · intro h
    obtain ⟨hl,he⟩ := (NoPadding.padded_accept _ x y).mp h
    obtain ⟨zs,hz,ha⟩ := (compiler_correct ..).mp he
    let a := zs.map Prod.fst
    let b := zs.map Prod.snd
    have hab : a.length = b.length := by simp [a,b]
    have hs : zs = a.zip b := List.zip_of_prod rfl rfl
    have hw := (edge_raw e a b).mp ⟨hab,hs ▸ ha⟩
    obtain ⟨hv,hu⟩ := domain e a b hw
    obtain ⟨p,hp⟩ := (listed e P T a).mp hv
    obtain ⟨q,hq⟩ := (listed e P T b).mp hu
    refine ⟨p,q,?_,?_,(edges e P T p q).mp (by rw [hp,hq]; exact hw)⟩
    · rw [hs,←zip_encode _ _ _ hab] at hz
      have hh := congrArg (List.map Prod.fst) hz
      rw [List.map_fst_zip hl.le,List.map_fst_zip (by simp [encode_length,hab])] at hh
      rw [bits,hp,hh]
    · rw [hs,←zip_encode _ _ _ hab] at hz
      have hh := congrArg (List.map Prod.snd) hz
      rw [List.map_snd_zip hl.symm.le,List.map_snd_zip (by simp [encode_length,hab])] at hh
      rw [bits,hq,hh]
  · rintro ⟨p,q,rfl,rfl,h⟩
    exact (binary_edges e P T p q).mpr h

#print axioms binary_domain
#print axioms binary_total
end FCRawIso
