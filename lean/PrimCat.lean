import PrimDFA
import PrimListOps
import RawAssembly

namespace PrimDFA
open Machines RawAssembly
variable {P A S T : Type}

private def subsets (l : List T) : List (List T) :=
  l.foldr (fun x r => r ++ r.map (x :: ·)) [[]]

private theorem filter_subsets (l : List T) (b : T → Bool) : l.filter b ∈ subsets l := by
  unfold subsets
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.foldr_cons,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

private theorem prim_subsets [Primcodable T] : Primrec (@subsets T) := by
  have h : Primrec (fun x : T × List (List T) => x.2 ++ x.2.map (x.1 :: ·)) :=
    Primrec.list_append.comp Primrec.snd (Primrec.list_map Primrec.snd
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
  exact Primrec.list_foldr Primrec.id (Primrec.const [[]]) (h.comp Primrec.snd).to₂

private def active [DecidableEq T] (g : Family P A T) (p : P) (b : Bool) (u : List T)
    (a : A) (t : T) : Bool :=
  (u.any fun x => decide (g.step p x a = t)) || (b && decide (t = g.start p))

def catF [DecidableEq T] (f : Family P A S) (g : Family P A T) : Family P A (S × List T) :=
  ⟨fun p => (f.states p).flatMap (fun s => (subsets (g.states p)).map (fun l => (s,l))),
    fun p => (f.start p, (g.states p).filter fun t =>
      f.out p (f.start p) && decide (t = g.start p)),
    fun p s a => (f.step p s.1 a, (g.states p).filter
      (active g p (f.out p (f.step p s.1 a)) s.2 a)),
    fun p s => s.2.any (g.out p),
    fun p => List.mem_flatMap.mpr ⟨_,f.start_mem p,
      List.mem_map.mpr ⟨_,filter_subsets _ _,rfl⟩⟩,
    fun p s hs a => by
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hs
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
      exact List.mem_flatMap.mpr ⟨_,f.step_mem p u hu a,
        List.mem_map.mpr ⟨_,filter_subsets _ _,rfl⟩⟩⟩

private theorem pr_active {R : Type} [Primcodable R] [Primcodable P] [Primcodable A]
    [Primcodable T] [DecidableEq T] (g : Family P A T) [hg : FirstOrder g]
    {p : R → P} {b : R → Bool} {u : R → List T} {a : R → A}
    (hp : Primrec p) (hb : Primrec b) (hu : Primrec u) (ha : Primrec a) :
    Primrec₂ (fun x t => active g (p x) (b x) (u x) (a x) t) := by
  have hs : Primrec (fun x : (R × T) × T => g.step (p x.1.1) x.2 (a x.1.1)) :=
    hg.step.comp (((hp.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).pair
      (ha.comp (Primrec.fst.comp Primrec.fst)))
  have hx : Primrec (fun x : (R × T) × T => decide (g.step (p x.1.1) x.2 (a x.1.1) = x.1.2)) :=
    Primrec.eq.comp hs (Primrec.snd.comp Primrec.fst)
  have ht : Primrec (fun x : R × T => decide (x.2 = g.start (p x.1))) :=
    Primrec.eq.comp Primrec.snd (hg.start.comp (hp.comp Primrec.fst))
  exact ((Primrec.dom_bool₂ (· || ·)).comp (PrimListOps.any (hu.comp Primrec.fst) hx.to₂)
    ((Primrec.dom_bool₂ (· && ·)).comp (hb.comp Primrec.fst) ht)).to₂

instance cat_prim [Primcodable P] [Primcodable A] [Primcodable S] [Primcodable T] [DecidableEq T]
    (f : Family P A S) (g : Family P A T) [hf : FirstOrder f] [hg : FirstOrder g] :
    FirstOrder (catF f g) := by
  have hs : Primrec (fun x : P × S => (subsets (g.states x.1)).map (fun t => (x.2,t))) :=
    Primrec.list_map (prim_subsets.comp (hg.states.comp Primrec.fst))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂
  have hi : Primrec (fun x : P × T => f.out x.1 (f.start x.1) && decide (x.2 = g.start x.1)) :=
    (Primrec.dom_bool₂ (· && ·)).comp (hf.out.comp Primrec.fst (hf.start.comp Primrec.fst))
      (Primrec.eq.comp Primrec.snd (hg.start.comp Primrec.fst))
  refine ⟨Primrec.list_flatMap hf.states hs.to₂,hf.start.pair (PrimListOps.filter hg.states hi.to₂),?_,?_⟩
  · have hp : Primrec (fun x : (P × S × List T) × A => x.1.1) := Primrec.fst.comp Primrec.fst
    have hx : Primrec (fun x : (P × S × List T) × A => f.step x.1.1 x.1.2.1 x.2) :=
      hf.step.comp ((hp.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)
    exact hx.pair (PrimListOps.filter (hg.states.comp hp)
      (pr_active g hp (hf.out.comp hp hx) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  · exact (PrimListOps.any (Primrec.snd.comp Primrec.snd)
      (hg.out.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

private def live {g : Family P A T} {e : P → DFA A} {p : P} (h : Simulates g e p)
    (l : List T) (u : (e p).S → Bool) : Prop :=
  (∀ t ∈ l, t ∈ g.states p ∧ ∃ y, u y = true ∧ h.relate t y) ∧
  (∀ y, u y = true → ∃ t ∈ l, h.relate t y)

def catSim [DecidableEq T] (f : Family P A S) (g : Family P A T) (d e : P → DFA A) (p : P)
    (hf : Simulates f d p) (hg : Simulates g e p) :
    Simulates (catF f g) (fun k => cat (d k) (e k)) p := by
  refine ⟨fun x y => hf.relate x.1 y.1 ∧ live hg x.2 y.2,⟨hf.init,?_⟩,?_,?_⟩
  · change live hg ((g.states p).filter (fun t =>
        f.out p (f.start p) && decide (t = g.start p)))
        (seed (e p) (fun _ => false) ((d p).out (d p).init))
    rw [hf.out _ _ hf.init]
    constructor
    · intro t ht
      obtain ⟨ht,ha⟩ := List.mem_filter.mp ht
      obtain ⟨hb,hc⟩ := (Bool.and_eq_true _ _).mp ha
      obtain rfl := of_decide_eq_true hc
      exact ⟨ht,_,(seed_ok ..).mpr (Or.inr ⟨hb,rfl⟩),hg.init⟩
    · intro y hy
      rcases (seed_ok ..).mp hy with h|⟨hb,rfl⟩
      · contradiction
      exact ⟨_, List.mem_filter.mpr ⟨g.start_mem p,
        (Bool.and_eq_true _ _).mpr ⟨hb,decide_eq_true rfl⟩⟩,hg.init⟩
  · intro x y a h
    have hs := hf.step _ _ a h.1
    refine ⟨hs,?_⟩
    change live hg ((g.states p).filter (active g p (f.out p (f.step p x.1 a)) x.2 a))
        (seed (e p) (push (e p) y.2 a) ((d p).out ((d p).step y.1 a)))
    rw [hf.out _ _ hs]
    constructor
    · intro t ht
      obtain ⟨ht,ha⟩ := List.mem_filter.mp ht
      refine ⟨ht,?_⟩
      rcases (Bool.or_eq_true _ _).mp ha with hx|hb
      · obtain ⟨u,hu,he⟩ := List.any_eq_true.mp hx
        obtain rfl := of_decide_eq_true he
        obtain ⟨_,z,hz,hr⟩ := h.2.1 _ hu
        exact ⟨_,(seed_ok ..).mpr (Or.inl ((push_ok ..).mpr ⟨_,hz,rfl⟩)),hg.step _ _ a hr⟩
      · obtain ⟨hacc,hc⟩ := (Bool.and_eq_true _ _).mp hb
        obtain rfl := of_decide_eq_true hc
        exact ⟨_,(seed_ok ..).mpr (Or.inr ⟨hacc,rfl⟩),hg.init⟩
    · intro z hz
      rcases (seed_ok ..).mp hz with hx|⟨hb,rfl⟩
      · obtain ⟨y',hy',rfl⟩ := (push_ok ..).mp hx
        obtain ⟨t,ht,hr⟩ := h.2.2 _ hy'
        exact ⟨_,List.mem_filter.mpr ⟨g.step_mem p t (h.2.1 _ ht).1 a,
          (Bool.or_eq_true _ _).mpr (Or.inl (List.any_eq_true.mpr ⟨_,ht,decide_eq_true rfl⟩))⟩,
          hg.step _ _ a hr⟩
      · exact ⟨_,List.mem_filter.mpr ⟨g.start_mem p,
          (Bool.or_eq_true _ _).mpr (Or.inr ((Bool.and_eq_true _ _).mpr ⟨hb,decide_eq_true rfl⟩))⟩,hg.init⟩
  · intro x y h
    change x.2.any (g.out p) = hasAcc (e p) y.2
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,hasAcc_ok]
    constructor
    · rintro ⟨t,ht,ha⟩
      obtain ⟨_,z,hz,hr⟩ := h.2.1 _ ht
      exact ⟨z,hz,(hg.out _ _ hr).symm.trans ha⟩
    · rintro ⟨z,hz,ha⟩
      obtain ⟨t,ht,hr⟩ := h.2.2 _ hz
      exact ⟨t,ht,(hg.out _ _ hr).trans ha⟩

#print axioms cat_prim
#print axioms catSim
end PrimDFA
