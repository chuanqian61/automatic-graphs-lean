import LayoutRows

namespace BC73Raw
open Slots

def Before (b : Block) (t : Nat) : Prop := b.l < t ∧ t ≤ b.r

def headFor (bs : List Block) (t : Nat) (h : Head) : Prop :=
  match h with
  | .begin => ∃ b ∈ bs, b.l=t
  | .cont => ∃ b ∈ bs, b.l<t ∧ t<b.r
  | .outside => ¬ ∃ b ∈ bs, inside b t

def Ordered (bs : List Block) := bs.Pairwise (fun b d => b.r ≤ d.l)
def Positive (bs : List Block) := ∀ b ∈ bs, b.l < b.r

theorem unique_between {bs : List Block} (o : Ordered bs) {a b : Block}
    (ha : a ∈ bs) (hb : b ∈ bs)
    (h1 : a.l < b.r) (h2 : b.l < a.r) : a = b := by
  induction bs with
  | nil => simp at ha
  | cons c bs ih =>
    obtain ⟨hd,ho⟩ := List.pairwise_cons.mp o
    rcases List.mem_cons.mp ha with he|ha
    · subst a
      rcases List.mem_cons.mp hb with he|hb
      · exact he.symm
      · have := hd _ hb; omega
    · rcases List.mem_cons.mp hb with he|hb
      · subst b
        have := hd _ ha; omega
      · exact ih ho ha hb

theorem at_unique {bs : List Block} (o : Ordered bs) {a b : Block}
    (ha : a ∈ bs) (hb : b ∈ bs) (h1 : inside a t) (h2 : inside b t) : a=b := by
  apply unique_between o ha hb <;> unfold inside at * <;> omega

theorem before_unique {bs : List Block} (o : Ordered bs) {a b : Block}
    (ha : a ∈ bs) (hb : b ∈ bs) (h1 : Before a t) (h2 : Before b t) : a=b := by
  apply unique_between o ha hb <;> unfold Before at * <;> omega

theorem after_head {bs : List Block} (o : Ordered bs) (pos : Positive bs)
    {t : Nat} {h : Head} (hh : headFor bs t h) {b : Block} (hb : b ∈ bs) :
    Before b (t+1) ↔
      match h with
      | .begin => b.l=t
      | .cont => Before b t
      | .outside => False := by
  have hp := pos b hb
  cases h with
  | outside =>
    refine ⟨fun e => hh ⟨b,hb,?_⟩,False.elim⟩
    unfold Before inside at *
    omega
  | begin =>
    obtain ⟨a,ha,hal⟩ := hh
    have ap := pos a ha
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have he := at_unique (t:=t) o ha hb (by unfold inside; omega) (by unfold Before inside at *; omega)
      simpa [← he] using hal
    · unfold Before
      omega
  | cont =>
    obtain ⟨a,ha,al,ar⟩ := hh
    refine ⟨fun h => ?_,fun h => ?_⟩
    · have he := at_unique (t:=t) o ha hb (by unfold inside; omega) (by unfold Before inside at *; omega)
      subst b
      unfold Before
      omega
    · have he := before_unique (t:=t) o ha hb (by unfold Before; omega) h
      subst b
      unfold Before
      omega

theorem end_head {bs : List Block} (o : Ordered bs) (pos : Positive bs)
    {t : Nat} {h : Head} (hh : headFor bs t h) {b : Block} (hb : b ∈ bs) :
    b.r=t ↔ Before b t ∧ h ≠ .cont := by
  have hp := pos b hb
  cases h with
  | outside =>
    refine ⟨fun e => ⟨by unfold Before; omega,by decide⟩,fun ⟨he,_⟩ => ?_⟩
    by_cases hn : b.r=t
    · exact hn
    · exact False.elim (hh ⟨b,hb,by unfold Before inside at *; omega⟩)
  | begin =>
    obtain ⟨a,ha,hl⟩ := hh
    have ap := pos a ha
    refine ⟨fun e => ⟨by unfold Before; omega,by decide⟩,fun ⟨he,_⟩ => ?_⟩
    by_cases hn : b.r=t
    · exact hn
    · have heq : a=b := at_unique (t:=t) o ha hb (by unfold inside; omega) (by unfold Before inside at *; omega)
      subst b
      unfold Before at he
      omega
  | cont =>
    obtain ⟨a,ha,al,ar⟩ := hh
    constructor
    · intro e
      have heq : a=b := before_unique (t:=t) o ha hb (by unfold Before; omega) (by unfold Before; omega)
      subst b
      omega
    · exact fun h => False.elim (h.2 rfl)

theorem headAt_layout (gs : Groups A) (t : Nat)
    (ht : t < (layoutSlots gs).length) :
    headFor (layoutBlocks gs) t ((layoutSlots gs)[t].head) := by
  induction gs generalizing t with
  | nil => simp [layoutSlots] at ht
  | cons g gs ih =>
    have hh : (layoutSlots (g::gs)).length = g.width + (layoutSlots gs).length := layoutWidth _ _
    by_cases hp : t<g.width
    · have hat : ((layoutSlots (g::gs))[t]).head = g.slots[t].head := by
        change ((g.slots ++ layoutSlots gs)[t]).head = _
        rw [List.getElem_append_left hp]
      rw [hat]
      cases g with
      | outside a =>
        have e : t=0 := by simpa [Segment.width,Segment.slots] using hp
        subst t
        change ¬ ∃ b ∈ (layoutBlocks gs).map (shift 1), inside b 0
        rintro ⟨b,hb,he⟩
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
        simp [inside,shift] at he
      | block a as =>
        cases t with
        | zero => exact ⟨⟨0,(Segment.block a as).width⟩,List.mem_append_left _ (by simp [Segment.blocks]),rfl⟩
        | succ n =>
          have hn : n < as.length := by simpa [Segment.width,Segment.slots] using hp
          change headFor _ (n+1) (((as.map (fun x : Stuff A => x.withHead .cont))[n]'(by simpa using hn)).head)
          simp only [List.getElem_map,Stuff.withHead,headFor]
          exact ⟨⟨0,(Segment.block a as).width⟩,List.mem_append_left _ (by simp [Segment.blocks]),Nat.zero_lt_succ _,hp⟩
    · have hre : g.width ≤ t := Nat.le_of_not_lt hp
      have lt : t-g.width < (layoutSlots gs).length := by rw [hh] at ht; omega
      have hg := ih (t-g.width) lt
      have hat : ((layoutSlots (g::gs))[t]).head = (layoutSlots gs)[t-g.width].head := by
        change ((g.slots ++ layoutSlots gs)[t]).head = _
        rw [List.getElem_append_right hre]
        rfl
      rw [hat]
      generalize he : (layoutSlots gs)[t-g.width].head = hl at hg ⊢
      cases hl with
      | outside =>
        rintro ⟨b,hb,he⟩
        rcases List.mem_append.mp hb with hm|hm
        · have := (segBound g b hm).2
          unfold inside at he
          omega
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
          apply hg
          refine ⟨z,hz,?_⟩
          simp [inside,shift] at he ⊢
          omega
      | begin =>
        obtain ⟨b,hb,he⟩ := hg
        exact ⟨shift g.width b,List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩),by simp [shift]; omega⟩
      | cont =>
        obtain ⟨b,hb,he₁,he₂⟩ := hg
        refine ⟨shift g.width b,List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩),?_,?_⟩ <;>
          simp only [shift] <;> omega

end BC73Raw
