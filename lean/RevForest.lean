import RevCollision
import RawReduction
import RectangleExact
namespace RevTape
open LinearDegree RawDegree History Machines
variable {Q G : Type}

theorem noCover {A : Type} (e : List A → List A → Prop)
    (h : ∀ d : DFA A, ∃ x y, e x y ∧ ∀ p, x.foldl d.step p=y.foldl d.step p)
    (ds : List (DFA A)) : ¬ coverPred (universal A) e ds := by
  obtain ⟨x,y,hxy,eq⟩ := h (RawReduction.combined ds)
  rintro ⟨hc,hi⟩
  obtain ⟨d,hd,hx⟩ := hc x rfl
  exact hi d hd x y rfl rfl hx ((RawReduction.equalCombined ds d hd x y (eq _)).mp hx) hxy

theorem neither (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (h : ∀ n, Frames.run (Tape.next m) s n ≠ none) (ds : List (DFA (Symbol Q G))) :
    ¬coverPred (universal _) (edge m s) ds ∧
    ¬coverPred (universal _) (fun x y => mergerRaw m s x y ∨ mergerRaw m s y x) ds := by
  constructor
  · apply noCover
    intro d
    obtain ⟨x,y,a,b⟩ := real_collision m s h d
    exact ⟨x,y,Or.inl a,b⟩
  · apply noCover
    intro d
    obtain ⟨x,y,a,b⟩ := forest_collision m s h d
    exact ⟨x,y,Or.inl a,b⟩

theorem firstZ {s : Tape.Config Q G} {xs ys : List (R Q G)}
    {x y : R Q G} {us vs : List (R Q G)}
    (hz : Z s x) (hw : Z s y) (hx : ∀ r ∈ xs, ¬Z s r) (hy : ∀ r ∈ ys, ¬Z s r)
    (he : xs++x::us=ys++y::vs) : xs=ys ∧ x=y ∧ us=vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,List.cons.inj he⟩
    | cons b bs => exact False.elim (hy b List.mem_cons_self ((List.cons.inj he).1 ▸ hz))
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (hx a List.mem_cons_self ((List.cons.inj he).1.symm ▸ hw))
    | cons b bs =>
      obtain ⟨e,f⟩ := List.cons.inj he
      obtain ⟨g,k⟩ := ih (ys:=bs) (fun _ hm => hx _ (List.mem_cons_of_mem _ hm))
        (fun _ hm => hy _ (List.mem_cons_of_mem _ hm)) f
      exact ⟨by rw [e,g],k⟩

theorem Merges.det {s : Tape.Config Q G} {u v w : List (R Q G)}
    (a : Merges s u v) (b : Merges s u w) : v=w := by
  induction a generalizing w with
  | nil => cases b; rfl
  | cons _ _ hz he _ ih =>
    cases b with
    | cons _ _ hw hw' h =>
      rw [uniqueZ s _ _ hz hw (he.trans hw'.symm),ih h]

theorem Merger.det {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y z : Layout Q G}
    (h : Merger m s x y) (k : Merger m s x z) : y=z := by
  cases h with
  | pack a u z t xs ys ts bs hu hz ht hp j b =>
    generalize he : (⟨a,(u::xs)++z::t::ts,0⟩ : Layout Q G) = x' at k
    cases k with
    | pack a' u' z' t' xs' ys' ts' bs' hu' hz' ht' hp' j' b' =>
      obtain ⟨rfl,hq,_⟩ := Word.mk.inj he
      obtain ⟨huv,rfl,hst⟩ := firstZ hz hz' hp hp' hq
      obtain ⟨rfl,rfl⟩ := List.cons.inj huv
      obtain ⟨rfl,rfl⟩ := List.cons.inj hst
      rw [right_det _ j j',b.det b']

theorem Merges.ok {s : Tape.Config Q G} {xs ys : List (R Q G)} (h : Merges s xs ys) :
    (∀ x ∈ xs, Z s x) ∧ (∀ y ∈ ys, Z s y) ∧ xs.length=2*ys.length ∧
    (xs.map Row.size).sum=(ys.map Row.size).sum := by
  induction h with
  | nil => simp
  | cons a b c e _ ih =>
    simp only [List.forall_mem_cons,List.length_cons,List.map_cons,List.sum_cons]
    exact ⟨⟨a,b,ih.1⟩,⟨c,ih.2.1⟩,by omega,by omega⟩

theorem sumAppend (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem Merger.ok {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Layout Q G}
    (h : Merger m s x y) : live x ∧ live y ∧ spanW x=spanW y := by
  cases h with
  | pack a u z t xs ys ts bs hu hz ht hp j b =>
    obtain ⟨hxs,hys⟩ := liveJoint j
    obtain ⟨hu',hv',_,he⟩ := b.ok
    have ht' := liveZ _ _ ht
    have h1 : ∀ r ∈ ts, good r := fun _ hr => liveZ _ _ (hu' _ hr)
    have h2 : ∀ r ∈ bs, good r := fun _ hr => liveZ _ _ (hv' _ hr)
    have h3 : ∀ r ∈ xs, good r := fun _ hr => hxs _ (List.mem_append_left _ hr)
    have hs : ((xs++[z]).map Row.size).sum=(ys.map Row.size).sum := by
      suffices hv : ∀ l k, Joint (original m s) l k → (l.map Row.size).sum=(k.map Row.size).sum from hv _ _ j
      intro l k hk
      induction hk with
      | nil => rfl
      | cons h _ ih => simp [ih,(clock m _ _ h).2]
    simp only [List.map_append,sumAppend,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at hs
    constructor
    · simp [live,liveI _ _ hu,liveZ _ _ hz,ht',h3,h1]
      intro r hr; rcases hr with h|rfl|rfl|h <;> first | assumption | exact h3 _ h | exact h1 _ h | exact liveZ _ _ hz
    constructor
    · simp [live,hys,ht',h2]
      intro r hr; rcases hr with h|rfl|h <;> first | assumption | exact hys _ h | exact h2 _ h
    · simp only [spanW,List.map_append,sumAppend,List.map_cons,List.sum_cons]
      omega

theorem functionalRaw {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y z : Text Q G}
    (h : mergerRaw m s x y) (k : mergerRaw m s x z) : y=z := by
  obtain ⟨u,v,a,rfl,rfl⟩ := h
  obtain ⟨u',v',b,eq,rfl⟩ := k
  have he := congrArg RawDegree.parse eq
  rw [parse_ok u a.ok.1,parse_ok u' b.ok.1] at he
  subst u'
  exact congrArg encode (a.det b)

theorem same_length {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Text Q G}
    (h : mergerRaw m s x y) : x.length=y.length := by
  obtain ⟨u,v,a,rfl,rfl⟩ := h
  rw [word_size u a.ok.1,word_size v a.ok.2.1]
  exact a.ok.2.2

#print axioms neither
#print axioms functionalRaw
#print axioms same_length
end RevTape
