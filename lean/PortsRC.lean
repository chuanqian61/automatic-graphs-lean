import PortsTrace
import GraphFiniteness

namespace PortsRC
open Machines
variable {A B : Type}

/-- DFA for the letterwise direct image; projection over all possible
original letters is determinized via the powerset of source states. -/
def push (a : Table A) (b : Table B) (s : A → B) (p : DFA A) : DFA B := by
  letI := p.tab.eq
  letI := b.eq
  exact ⟨_,powers p.tab,fun q => decide (q=p.init),
    fun f y t => p.tab.values.any fun q => f q && a.values.any fun x =>
      decide (s x=y) && decide (t=p.step q x),
    fun f => p.tab.values.any fun q => f q && p.out q⟩

theorem push_aux (a : Table A) (b : Table B) (s : A → B) (p : DFA A)
    (w : List B) (f : p.S → Bool) :
    (push a b s p).out (w.foldl (push a b s p).step f) = true ↔
      ∃ q, f q = true ∧ ∃ x : List A, x.map s = w ∧ p.out (x.foldl p.step q) = true := by
  induction w generalizing f with
  | nil =>
    simp only [List.foldl_nil,push,List.any_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨q,_,h,k⟩
      exact ⟨q,h,[],rfl,k⟩
    · rintro ⟨q,h,x,hx,k⟩
      have he := List.map_eq_nil_iff.mp hx
      subst x
      exact ⟨q,p.tab.all q,h,k⟩
  | cons y w ih =>
    rw [List.foldl_cons]
    refine (ih ((push a b s p).step f y)).trans ?_
    simp only [push,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨_,⟨q,_,hq,x,_,hx,rfl⟩,l,hl,he⟩
      exact ⟨q,hq,x::l,by simp [hx,hl],he⟩
    · rintro ⟨q,hq,l,hl,he⟩
      cases l with
      | nil => simp at hl
      | cons x l =>
        obtain ⟨hx,ht⟩ := List.cons.inj hl
        exact ⟨_,⟨q,p.tab.all q,hq,x,a.all x,hx,rfl⟩,l,ht,he⟩

theorem push_spec (a : Table A) (b : Table B) (s : A → B) (p : DFA A)
    (w : List B) :
    acc (push a b s p) w ↔ ∃ x, x.map s = w ∧ acc p x := by
  unfold acc
  rw [push_aux]
  simp [push]

def pull (s : A → B) (p : DFA B) : DFA A :=
  ⟨_,p.tab,p.init,fun q x => p.step q (s x),p.out⟩

theorem pull_spec (s : A → B) (p : DFA B) (w : List A) :
    acc (pull s p) w ↔ acc p (w.map s) := by
  unfold acc
  simp only [pull,List.foldl_map]

def port (d : DFA A) (s r : A → B) (x y : List B) : Prop :=
  ∃ u, acc d u ∧ u.map s = x ∧ u.map r = y

def line (s r : A → B) (u v : List A) := u.map r = v.map s

def cover (d : DFA A) (e : List A → List A → Prop) (ds : List (DFA A)) : Prop :=
  (∀ u, acc d u → ∃ q ∈ ds, acc q u) ∧
    ∀ q ∈ ds, ∀ u v, acc d u → acc d v → acc q u → acc q v → ¬e u v

theorem symm_cover (d : DFA A) (e : List A → List A → Prop) (ds : List (DFA A)) :
    cover d (fun x y => e x y ∨ e y x) ds ↔ cover d e ds :=
  ⟨fun h => ⟨h.1,fun q hm u v hu hv cu cv he => h.2 q hm u v hu hv cu cv (.inl he)⟩,
   fun h => ⟨h.1,fun q hm u v hu hv cu cv he => he.elim
     (h.2 q hm u v hu hv cu cv) (h.2 q hm v u hv hu cv cu)⟩⟩

/-- Each original color pulls back unchanged along source. -/
theorem pull_colors (d : DFA A) (s r : A → B) (ds : List (DFA B))
    (h : cover (universal B) (port d s r) ds) :
    cover d (line s r) (ds.map (pull s)) := by
  constructor
  · intro u _
    obtain ⟨q,hq,hc⟩ := h.1 (u.map s) rfl
    exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,(pull_spec ..).mpr hc⟩
  · intro q hq u v hu _ cu cv he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact h.2 p hp _ _ rfl rfl ((pull_spec ..).mp cu) ((pull_spec ..).mp cv) ⟨u,hu,rfl,he⟩

/-- No functionality required. The color t when pushed to source is
present at the tail and absent at the head of the corresponding edge. -/
theorem push_colors (a : Table A) (b : Table B) (d : DFA A) (s r : A → B)
    (ds : List (DFA A)) (h : cover d (line s r) ds) :
    cover (universal B) (port d s r)
      (signatureClasses (ds.map (fun t => push a b s (conj d t)))) := by
  refine ⟨fun x _ => signatures_cover _ x,?_⟩
  intro q hq x y _ _ cx cy he
  obtain ⟨u,hu,rfl,rfl⟩ := he
  obtain ⟨t,ht,cu⟩ := h.1 u hu
  have hx : acc (push a b s (conj d t)) (u.map s) :=
    (push_spec ..).mpr ⟨u,rfl,(both ..).mpr ⟨hu,cu⟩⟩
  have hy := (signatures_agree _ q hq _ _ cx cy _
    (List.mem_map.mpr ⟨t,ht,rfl⟩)).mp hx
  obtain ⟨v,hv,cv⟩ := (push_spec ..).mp hy
  obtain ⟨hd,htv⟩ := (both ..).mp cv
  exact h.2 t ht u v hu hd cu htv hv.symm

theorem equivalence (a : Table A) (b : Table B) (d : DFA A) (s r : A → B) :
    (∃ ds, cover d (line s r) ds) ↔
    ∃ cs, cover (universal B) (port d s r) cs :=
  ⟨fun ⟨ds,h⟩ => ⟨_,push_colors a b d s r ds h⟩,
    fun ⟨cs,h⟩ => ⟨_,pull_colors d s r cs h⟩⟩

theorem relates (d : DFA A) (e : DFA (PadPair A)) (r : List A → List A → Prop)
    (hr : ∀ u v, acc d u → acc d v → (acc e (zipPad u v) ↔ r u v ∨ r v u)) :
    regularColor d e ↔ ∃ ds, cover d r ds := by
  unfold regularColor
  refine exists_congr fun ds => ?_
  rw [← symm_cover]
  constructor
  · intro h
    exact ⟨h.1,fun q hm u v hu hv cu cv he =>
      h.2 q hm u v hu hv cu cv ((hr u v hu hv).mpr he)⟩
  · intro h
    exact ⟨h.1,fun q hm u v hu hv cu cv he =>
      h.2 q hm u v hu hv cu cv ((hr u v hu hv).mp he)⟩

#print axioms equivalence
#print axioms relates
end PortsRC
