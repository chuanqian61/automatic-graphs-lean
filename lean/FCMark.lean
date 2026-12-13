import FCWordDFA
import FCSwitchBridge

namespace FCMark
open FCSlotDFA FCRawSwitch FCSwitch
variable {A : Type}

def options : List Bool → List (List Bool)
  | [] => []
  | b :: s =>
    let l := (options s).map (List.cons false)
    if b then (true :: List.replicate s.length false) :: l else l

theorem distinct (s : List Bool) : (options s).Nodup := by
  induction s with
  | nil => simp [options]
  | cons b s ih =>
    have h := ih.map (f:=List.cons false) (by intros _ _ he; exact (List.cons.inj he).2)
    cases b <;> simp [options,h]

theorem length_eq (s : List Bool) :
    (options s).length = (s.filter id).length := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [options,ih]

theorem widths (s t : List Bool) (h : t ∈ options s) : t.length = s.length := by
  induction s generalizing t with
  | nil => simp [options] at h
  | cons b s ih =>
    cases b
    · simp only [options,Bool.false_eq_true,↓reduceIte,List.mem_map] at h
      obtain ⟨v,hv,rfl⟩ := h
      simp [ih v hv]
    · simp only [options,↓reduceIte,List.mem_cons,List.mem_map] at h
      rcases h with rfl | ⟨v,hv,rfl⟩
      · simp
      · simp [ih v hv]

variable (e : A → Bool)

def allowed (x : Word A) := x.map (fun p => e p.2)

theorem zeros (s : Slot A) :
    tags s = List.replicate s.length false ↔ (tags s).count true = 0 := by
  rw [List.eq_replicate_iff,List.count_eq_zero]
  simp only [tags,List.length_map,true_and]
  constructor
  · exact fun h ht => Bool.noConfusion (h _ ht)
  · intro h b hb
    cases b with
    | true => contradiction
    | false => rfl

theorem tag_ok (s : Slot A) :
    tags s ∈ options (allowed e (base s)) ↔
      (tags s).count true = 1 ∧ ∀ p ∈ s, p.2 = true → e p.1.2 = true := by
  induction s with
  | nil => simp [tags,allowed,base,options]
  | cons p s ih =>
    change p.2 :: tags s ∈ options (e p.1.2 :: allowed e (base s)) ↔
      (p.2 :: tags s).count true = 1 ∧ _
    have hl : (allowed e (base s)).length = s.length := by simp [allowed,base]
    cases hd : p.2 <;> cases he : e p.1.2 <;>
      simp [options,hl,zeros,ih,List.count_cons,hd,he]
    all_goals
      intro h; constructor <;> intro b hb <;> exact False.elim ((List.count_eq_zero.mp h) (List.mem_map.mpr ⟨_,hb,rfl⟩))

variable {D : Source A} {L : Library} (P : Presentation D L)

structure Track where
  bits : L.I → List Bool
  cap : ∀ i, ((bits i).filter id).length = L.n i
  immutable : ∀ i v, allowed e (code P i v) = bits i

variable (T : Track e P)
def mark (i : L.I) (n : Fin (L.n i)) :=
  (options (T.bits i)).get (Fin.cast ((length_eq _).trans (T.cap i)).symm n)

theorem injective (i : L.I) : Function.Injective (mark e P T i) := by
  intro a b h
  have he := (distinct _).get_inj_iff.mp h
  have hv := congrArg Fin.val he; exact Fin.ext hv

theorem allMarks (i : L.I) (s : List Bool) :
    s ∈ options (T.bits i) ↔ ∃ n, mark e P T i n = s := by
  rw [List.mem_iff_get]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨Fin.cast ((length_eq _).trans (T.cap i)) n, rfl⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,rfl⟩

def slot (i : L.I) (v : Vertex (L.switch i)) (n : Fin (L.n i)) : Slot A :=
  (code P i v).zip (mark e P T i n)

theorem width (i : L.I) (v : Vertex (L.switch i)) (n : Fin (L.n i)) :
    (mark e P T i n).length = (code P i v).length := by
  have h := widths (T.bits i) _ ((allMarks e P T i _).mpr ⟨n,rfl⟩)
  rw [← T.immutable i v] at h
  simpa [allowed] using h

@[simp] theorem base_slot (i : L.I) (v : Vertex (L.switch i)) (n : Fin (L.n i)) :
    base (slot e P T i v n) = code P i v :=
  List.map_fst_zip (width e P T i v n).symm.le

@[simp] theorem tags_slot (i : L.I) (v : Vertex (L.switch i)) (n : Fin (L.n i)) :
    tags (slot e P T i v n) = mark e P T i n :=
  List.map_snd_zip (width e P T i v n).le

theorem exactly (s : Slot A) :
    Good D e s ↔ ∃ i v n, slot e P T i v n = s := by
  unfold Good
  rw [←tag_ok,←vertexExact,←VAccept,coverage P]
  constructor
  · rintro ⟨⟨i,v,h⟩,ht⟩
    rw [←h,T.immutable,allMarks e P T] at ht
    obtain ⟨n,hn⟩ := ht
    exact ⟨i,v,n,(List.zip_of_prod h.symm hn.symm).symm⟩
  · rintro ⟨i,v,n,rfl⟩
    rw [base_slot,tags_slot,T.immutable,allMarks e P T]
    exact ⟨⟨i,v,rfl⟩,⟨n,rfl⟩⟩

#print axioms exactly
end FCMark
