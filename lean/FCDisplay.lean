import FCMark
import FCTapeAdapter

namespace FCDisplay
open FCSwitch FCRawSwitch FCSlotDFA FCSegments FCMark FCWordDFA
variable {A : Type} {D : Source A} {L : Library} (e : A → Bool) (P : Presentation D L) (T : Track e P)

theorem agrees {i j : L.I} (x : Vertex (L.switch i)) (y : Vertex (L.switch j))
    (a : Fin (L.n i)) (b : Fin (L.n j)) (w : Duo A)
    (hl : left w = slot e P T i x a) (hr : right w = slot e P T j y b)
    (h : Pass D e w) : i = j := by
  have h' := h.2.2.2
  rw [hl,hr,base_slot,base_slot] at h'
  rcases h' with he|he
  · exact code_key P he
  · exact apart P i j x y ((edgeExact D _ _).mpr he)

theorem slot_width (i : L.I) (x : Vertex (L.switch i)) (a : Fin (L.n i)) :
    (slot e P T i x a).length = (T.bits i).length := by
  rw [←T.immutable i x,allowed,List.length_map]
  simpa [base] using congrArg List.length (base_slot e P T i x a)

theorem slot_pass {i : L.I} (x y : Vertex (L.switch i)) (a b : Fin (L.n i)) (w : Duo A)
    (hl : left w = slot e P T i x a) (hr : right w = slot e P T i y b) :
    Pass D e w ↔ a ≠ b ∧ (x = y ∨ FCSwitch.Edge (L.switch i) x y) := by
  have h₁ := (exactly e P T _).mpr ⟨i,x,a,rfl⟩
  have h₂ := (exactly e P T _).mpr ⟨i,y,b,rfl⟩
  simp only [Pass,hl,hr,h₁,h₂,true_and,tags_slot,base_slot,
    (injective e P T i).ne_iff,(code_unique P i).eq_iff]
  exact and_congr_right fun _ => or_congr Iff.rfl ((edgeExact D _ _).symm.trans (graph P i x y))

theorem diff_iff {i : L.I} (x y : Vertex (L.switch i)) (a b : Fin (L.n i)) (w : Duo A)
    (hl : left w = slot e P T i x a) (hr : right w = slot e P T i y b) :
    differs D w = true ↔ x ≠ y := by
  rw [differs_iff,hl,hr,base_slot,base_slot,(code_unique P i).ne_iff]

abbrev Row (L : Library) := FCExact.Layer (family L)
abbrev Block (M : Row L) := FCExact.Block (family L) M
abbrev Point (L : Library) := FCExact.Vertex (family L)

def col (M : Row L) (x : Block M) (i : Fin M.m) := slot e P T (M.key i) (x.1 i) (x.2 i)
def display (x : Point L) : Raw A := encode (List.ofFn (col e P T x.1 x.2))

theorem encode_unique {B : Type} : Function.Injective (@encode B) := by
  intro a b h
  exact (Prod.mk.inj (((split_exact _ a).mpr h.symm).symm.trans
    ((split_exact _ b).mpr rfl))).1

theorem shown (x : Point L) : IsVertex D e (display e P T x) := by
  refine ⟨_,rfl,?_,?_⟩
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_ofFn,List.length_nil] at hl
    exact (Nat.ne_of_gt x.1.pos) hl
  · intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (exactly e P T _).mpr ⟨_,_,_,rfl⟩

theorem listed (x : Raw A) : IsVertex D e x ↔ ∃ p, display e P T p = x := by
  constructor
  · rintro ⟨ys,rfl,hn,hy⟩
    have hc (i : Fin ys.length) := (exactly e P T _).mp (hy _ (ys.get_mem i))
    choose k v n h using hc
    let M : Row L := ⟨ys.length,List.length_pos_of_ne_nil hn,k⟩
    let p : Point L := ⟨M,v,n⟩
    refine ⟨p,congrArg encode ?_⟩
    refine (congrArg List.ofFn ?_).trans (List.ofFn_get ys)
    exact funext h
  · rintro ⟨p,rfl⟩
    exact shown e P T p

theorem count_ofFn {m : ℕ} {B : Type} (f : Fin m → B) (p : B → Bool)
    (s : Finset (Fin m)) (h : ∀ i, p (f i) = true ↔ i ∈ s) :
    ((List.ofFn f).filter p).length = s.card := by
  rw [List.ofFn_eq_map,List.filter_map,List.length_map]
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext i
  simpa only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and] using h i


theorem unique : Function.Injective (display e P T) := by
  rintro ⟨⟨m,hm,k⟩,x⟩ ⟨⟨n,hn,j⟩,y⟩ h
  have hf := encode_unique h
  have he : m = n := by simpa only [List.length_ofFn] using congrArg List.length hf
  subst n
  have hh := congrFun (List.ofFn_inj.mp hf)
  have hk : k = j := by
    funext i
    have hb := congrArg FCSlotDFA.base (hh i)
    simp only [col,base_slot] at hb
    exact code_key P hb
  subst j
  have hxy : x = y := by
    apply Prod.ext
    · funext i
      have hb := congrArg FCSlotDFA.base (hh i)
      simp only [col,base_slot] at hb
      exact code_unique P (k i) hb
    · funext i
      have hb := congrArg FCSlotDFA.tags (hh i)
      simp only [col,tags_slot] at hb
      exact injective e P T (k i) hb
  cases hxy
  rfl

theorem local_iff (M : Row L) (x y : Block M) (f : Fin M.m → Duo A)
    (hl : ∀ i, left (f i) = col e P T M x i)
    (hr : ∀ i, right (f i) = col e P T M y i) :
    ((∀ w ∈ List.ofFn f, Pass D e w) ∧ ((List.ofFn f).filter (differs D)).length % 2 = 1)
       ↔ FCExact.blockEdge (family L) M x y := by
  classical
  have he : ∀ i, differs D (f i) = true ↔ i ∈ FCLayer.changed x.1 y.1 := by
    intro i
    rw [diff_iff e P T _ _ _ _ _ (hl i) (hr i)]
    simp only [FCLayer.changed,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [count_ofFn _ _ _ he]
  constructor
  · rintro ⟨hp,hc⟩
    have hh (i : Fin M.m) := (slot_pass e P T _ _ _ _ _ (hl i) (hr i)).mp
      (hp (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
    exact ⟨⟨fun i => (hh i).2,hc⟩,fun i => (hh i).1⟩
  · intro hb
    refine ⟨?_,hb.1.2⟩
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact (slot_pass e P T _ _ _ _ _ (hl i) (hr i)).mpr ⟨hb.2 i,hb.1.1 i⟩

theorem edges (p q : Point L) :
    IsEdge D e (display e P T p) (display e P T q) ↔ Full L p q := by
  constructor
  · rcases p with ⟨⟨m,hm,k⟩,x⟩
    rcases q with ⟨⟨n,hn,j⟩,y⟩
    rintro ⟨ws,hx,hy,_,hp,hc⟩
    have hl := encode_unique hx
    have hr := encode_unique hy
    have lm : m = ws.length := by
      simpa only [List.length_ofFn,List.length_map] using congrArg List.length hl
    have ln : n = ws.length := by
      simpa only [List.length_ofFn,List.length_map] using congrArg List.length hr
    subst m; subst n
    conv_rhs at hl => rw [← List.ofFn_get ws,List.map_ofFn]
    conv_rhs at hr => rw [← List.ofFn_get ws,List.map_ofFn]
    have al := congrFun (List.ofFn_inj.mp hl.symm)
    have ar := congrFun (List.ofFn_inj.mp hr.symm)
    have hk : k = j := by
      funext i
      exact agrees e P T _ _ _ _ _ (al i) (ar i) (hp _ (ws.get_mem i))
    subst j
    apply FCExact.Edge.slot
    apply (local_iff e P T _ _ _ ws.get al ar).mp
    rw [List.ofFn_get]
    exact ⟨hp,hc⟩
  · intro h
    cases h with
    | slot M x y h =>
      let f := fun i => (col e P T M x i).zip (col e P T M y i)
      have he (i) : (col e P T M x i).length = (col e P T M y i).length := by
        rw [col,col,slot_width,slot_width]
      have hl (i) : left (f i) = col e P T M x i := List.map_fst_zip (he i).le
      have hr (i) : right (f i) = col e P T M y i := List.map_snd_zip (he i).symm.le
      refine ⟨List.ofFn f,?_,?_,?_,(local_iff e P T M x y f hl hr).mpr h⟩
      · rw [List.map_ofFn]
        exact congrArg encode (congrArg List.ofFn (funext hl).symm)
      · rw [List.map_ofFn]
        exact congrArg encode (congrArg List.ofFn (funext hr).symm)
      · intro hnil
        apply Nat.ne_of_gt M.pos
        simpa only [List.length_ofFn,List.length_nil] using congrArg List.length hnil

def tapeTrack {B Q G : Type} (d : FCTapeAdapter.Input B Q G) (I : FCTapeAdapter.Init d)
    (marks : B → Bool) (h : ∀ z, d.count z = (z.filter marks).length) :
    Track (fun a => marks a.1) (FCTapeAdapter.presentation d I) where
  bits i := i.val.map marks
  cap := by
    intro i
    change _ = d.count i.val
    rw [List.filter_map,List.length_map,h]
    rfl
  immutable := by
    intro i v
    cases v <;>
      simp only [allowed,code,tag,FCTapeAdapter.presentation,List.map_map,Function.comp_def]
    · rename_i c
      exact (List.map_map (l:=FCTapeAdapter.name d i c) (g:=marks) (f:=Prod.fst)).symm.trans
        (congrArg (List.map marks) (FCTapeAdapter.fst d i c))
    · rename_i c
      exact (List.map_map (l:=FCTapeAdapter.name d i c.val) (g:=marks) (f:=Prod.fst)).symm.trans
        (congrArg (List.map marks) (FCTapeAdapter.fst d i c.val))

#print axioms listed
#print axioms unique
#print axioms edges
#print axioms tapeTrack
end FCDisplay
