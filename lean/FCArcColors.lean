import FCArcBase

namespace FCArc
open Machines FixedBlocks
variable {A : Type} (a : Table A) (v : DFA A) (e : DFA (PadPair A))

theorem oriented (hs : ScopeEnd.simpleOn v e) (hl : Equal v e)
    (x y : List A) (hx : acc v x) (hy : acc v y) (h : acc e (zipPad x y)) :
    Oriented a v e x y ∨ Oriented a v e y x := by
  have hn : x ≠ y := by rintro rfl; exact hs.1 x hx h
  rcases order a x y (hl x y hx hy h) hn with hlt|hlt
  · exact Or.inl ⟨hx,hy,hlt,h⟩
  · exact Or.inr ⟨hy,hx,hlt,(hs.2 x y hx hy).mp h⟩

theorem realize (hl : Equal v e) (x y : List A) (h : Oriented a v e x y) :
    ∃ z, acc (arc a v e) z ∧ fst z = x ∧ snd z = y := by
  have hv := hl x y h.1 h.2.1 h.2.2.2
  refine ⟨x.zip y,(arc_ok ..).mpr ?_,List.map_fst_zip hv.le,List.map_snd_zip hv.symm.le⟩
  rwa [fst,snd,List.map_fst_zip hv.le,List.map_snd_zip hv.symm.le]

theorem adjacent (hs : ScopeEnd.simpleOn v e) (x y : W A) (hx : acc (arc a v e) x)
    (hy : acc (arc a v e) y) (h : snd x = fst y ∨ fst x = snd y) :
    acc e (zipPad (fst x) (fst y)) := by
  have hx' := (arc_ok ..).mp hx
  have hy' := (arc_ok ..).mp hy
  rcases h with h|h
  · rw [←h]; exact hx'.2.2.2
  · rw [h]; exact (hs.2 _ _ hy'.1 hy'.2.1).mp hy'.2.2.2

theorem finite (hs : ScopeEnd.simpleOn v e) (hl : Equal v e) :
    finiteColor (V a v e) (E a) ↔ finiteColor v e := by
  classical
  constructor
  · rintro ⟨k,c,hc⟩
    let Z := Fin (k+1) → Bool
    let b := fun (x : List A) (i : Fin (k+1)) =>
      decide (∃ z, acc (arc a v e) z ∧ fst z = x ∧ c (bits a z) = i)
    have hd (x y) (h : Oriented a v e x y) : b x ≠ b y := by
      obtain ⟨z,hz,rfl,rfl⟩ := realize a v e hl x y h
      have hb : b (fst z) (c (bits a z)) = true := decide_eq_true ⟨z,hz,rfl,rfl⟩
      intro he
      rw [he] at hb
      obtain ⟨w,hw,eq,heq⟩ := of_decide_eq_true hb
      exact hc _ _ ((vert ..).mpr ⟨z,hz,rfl⟩) ((vert ..).mpr ⟨w,hw,rfl⟩)
        ((exactE ..).mpr (Or.inl eq.symm)) heq.symm
    refine ⟨Fintype.card Z,fun x => ((Fintype.equivFin Z) (b x)).castSucc,?_⟩
    intro x y hx hy h he
    have hh := congrArg Fin.val he
    have hb : b x = b y := (Fintype.equivFin Z).injective (Fin.ext hh)
    exact (oriented a v e hs hl x y hx hy h).elim
      (fun ho => hd x y ho hb) (fun ho => hd y x ho hb.symm)
  · rintro ⟨k,c,hc⟩
    refine ⟨k,transportColor (Machines.prod a a) (fun z => c (fst z)) 0,?_⟩
    intro b d hb hd h
    obtain ⟨x,hx,rfl⟩ := (vert ..).mp hb
    obtain ⟨y,hy,rfl⟩ := (vert ..).mp hd
    rw [bits,transportColor_on_vertex,transportColor_on_vertex]
    exact hc _ _ ((arc_ok ..).mp hx).1 ((arc_ok ..).mp hy).1
      (adjacent a v e hs x y hx hy ((exactE ..).mp h))

theorem zip_swap (x y : List A) : (x.zip y).map Prod.swap = y.zip x := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih => cases y <;> simp [ih]

def outgoing (d : DFA (A × A)) :=
  proj a (universal A) (RawScanners.preMap (conj (arc a v e) d) Prod.swap)

theorem outgoing_ok (d : DFA (A × A)) (x : List A) :
    acc (outgoing a v e d) x ↔ ∃ z, acc (arc a v e) z ∧ fst z = x ∧ acc d z := by
  rw [outgoing,project]
  simp only [RawScanners.preMap_ok,zip_swap,both]
  constructor
  · rintro ⟨y,hl,_,hv,h⟩
    exact ⟨_,hv,List.map_fst_zip hl.symm.le,h⟩
  · rintro ⟨z,hz,rfl,h⟩
    have he : z = (fst z).zip (snd z) := List.zip_of_prod rfl rfl
    exact ⟨snd z,(endpoints z).symm,rfl,by rwa [←he],by rwa [←he]⟩

theorem raw_regular (hs : ScopeEnd.simpleOn v e) (hl : Equal v e) :
    regularColor (arc a v e) (NoPadding.rejectPads (link a)) ↔ regularColor v e := by
  constructor
  · rintro ⟨ds,cov,ind⟩
    let tests := ds.map (outgoing a v e)
    have hd (x y) (h : Oriented a v e x y) : codeWord tests x ≠ codeWord tests y := by
      obtain ⟨z,hz,rfl,rfl⟩ := realize a v e hl x y h
      obtain ⟨d,hm,ha⟩ := cov z hz
      have ht : outgoing a v e d ∈ tests := List.mem_map_of_mem hm
      intro he
      have hb := (List.map_inj_left.mp he) _ ht
      have hv : acc (outgoing a v e d) (fst z) := (outgoing_ok ..).mpr ⟨z,hz,rfl,ha⟩
      have hu : acc (outgoing a v e d) (snd z) := hb.symm.trans hv
      obtain ⟨w,hw,eq,hw'⟩ := (outgoing_ok ..).mp hu
      exact ind d hm _ _ hz hw ha hw' ((NoPadding.padded_accept ..).mpr
        ((link_ok ..).mpr (Or.inl eq.symm)))
    refine ⟨(bitWords tests.length).map (codeDFA tests),?_,?_⟩
    · intro x _
      exact ⟨_,List.mem_map.mpr ⟨codeWord tests x,(mem_bitWords ..).mpr (by simp [codeWord]),rfl⟩,
        (codeDFA_correct ..).mpr rfl⟩
    · intro d hm x y hx hy ha hb h
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
      have he := ((codeDFA_correct ..).mp ha).trans ((codeDFA_correct ..).mp hb).symm
      exact (oriented a v e hs hl x y hx hy h).elim
        (fun ho => hd x y ho he) (fun ho => hd y x ho he.symm)
  · rintro ⟨ds,cov,ind⟩
    refine ⟨ds.map BC73Raw.leftDFA,?_,?_⟩
    · intro x hx
      obtain ⟨d,hm,hd⟩ := cov _ ((arc_ok ..).mp hx).1
      exact ⟨_,List.mem_map.mpr ⟨d,hm,rfl⟩,(BC73Raw.left_ok ..).mpr hd⟩
    · intro d hm x y hx hy ha hb h
      obtain ⟨d',hd,rfl⟩ := List.mem_map.mp hm
      exact ind _ hd _ _ ((arc_ok ..).mp hx).1 ((arc_ok ..).mp hy).1
        ((BC73Raw.left_ok ..).mp ha) ((BC73Raw.left_ok ..).mp hb)
        (adjacent a v e hs _ _ hx hy ((link_ok ..).mp ((NoPadding.padded_accept ..).mp h)))

theorem regular (hs : ScopeEnd.simpleOn v e) (hl : Equal v e) :
    regularColor (V a v e) (E a) ↔ regularColor v e := by
  rw [V,E,←ScopeEnd.family_iff,←raw_regular a v e hs hl,←ScopeEnd.family_iff]
  exact exists_congr (fun n => binary_regular_family ..)

#print axioms finite
#print axioms regular
end FCArc
