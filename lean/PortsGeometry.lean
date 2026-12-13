import PortsSelect

/-! A forest diameter bound is inherited even after an arbitrary regular
filter has been imposed on the *names*. We do not claim the same for
general graphs, since deleting a shortcut can increase distances. -/
namespace PortsTrace
open Machines FixedBlocks PortsRC ForestWalk
variable {B : Type}

def raw (d : DFA (B × B)) (u v : List B) :=
  sameLengthEdge d u v ∨ sameLengthEdge d v u

def subNames (d : DFA (B × B)) (l : DFA (Mark d)) :=
  ∀ w, acc l w → localWord (rule d) w

theorem filtered_sub (b : Table B) (d : DFA (B × B)) (s t : d.S)
    (o x y : B × B) (n : Nat) :
    subNames d (filtered (prod b b) d s t o x y n) :=
  fun _ hw => ((byFactor_spec ..).mp hw).1

theorem all_sub (b : Table B) (d : DFA (B × B)) :
    subNames d (machine (alphabet (prod b b) d) (rule d)) :=
  fun _ hw => (machine_spec ..).mp hw

theorem base_sub {d : DFA (B × B)} {l : DFA (Mark d)} (h : subNames d l)
    {u v} (he : base l (src d) (dst d) u v) : raw d u v := by
  have hz : ∀ x y, port l (src d) (dst d) x y → sameLengthEdge d x y := by
    rintro _ _ ⟨w,hw,rfl,rfl⟩
    exact ⟨by simp,by rw [reconstruct]; exact ((local_spec ..).mp (h w hw)).2.2⟩
  exact he.imp (hz u v) (hz v u)

theorem base_tree {d : DFA (B × B)} {l : DFA (Mark d)} (h : subNames d l)
    (fr : TreeLike (raw d)) : TreeLike (base l (src d) (dst d)) :=
  ⟨fun _ _ e => e.symm,fun u e => fr.loopless u (base_sub h e),
    fun p k hk hp => fr.noCycle p k hk (fun i hi => base_sub h (hp i hi))⟩

theorem base_diameter {d : DFA (B × B)} {l : DFA (Mark d)} (h : subNames d l)
    (fr : TreeLike (raw d)) {n b : Nat} (hd : diameterAtMost (raw d) n b) :
    diameterAtMost (base l (src d) (dst d)) n b := by
  intro p k hp hl
  obtain ⟨q,m,hq,h0,hm,ht⟩ := simplify_path hp
  have path : Path (raw d) q m := fun i hi => base_sub h (hq i hi)
  obtain ⟨u,j,hu,h1,h2,hb⟩ := hd q m path (h0 ▸ hl)
  exact ⟨q,m,hq,h0,hm,Nat.le_trans (geodesic fr path ht hu h1 h2) hb⟩

theorem preserve {d : DFA (B × B)} {l : DFA (Mark d)} (h : subNames d l)
    (hf : ∀ x y z, sameLengthEdge d x y → sameLengthEdge d x z → y = z)
    (fr : TreeLike (raw d)) (bound : Nat → Nat)
    (hb : ∀ n, diameterAtMost (raw d) n (bound n)) :
    faithful l (src d) ∧ TreeLike (arc l (src d) (dst d)) ∧
    ∀ n, diameterAtMost (arc l (src d) (dst d)) n (bound n) := by
  have hs : faithful l (src d) :=
    fun u v hu hv => source_injective d hf (h u hu) (h v hv)
  exact ⟨hs,inherits_tree hs (base_tree h fr),
    fun n => inherits_diameter hs (base_tree h fr) (base_diameter h fr (hb n))⟩

theorem common_color {d : DFA (B × B)} {l : DFA (Mark d)} (h : subNames d l)
    {C : Type} (c : List B → C) (hc : ∀ u v, raw d u v → c u ≠ c v) :
    ∀ u v, arc l (src d) (dst d) u v → c (u.map (src d)) ≠ c (v.map (src d)) :=
  inherits_colors c (fun x y e => hc x y (base_sub h e))

theorem finiteLayer (a : Table B) (d : DFA (B × B)) (l : DFA (Mark d)) (x : List (Mark d)) :
    ∃ xs : List (List (Mark d)), ∀ (p : Nat → List (Mark d)) k,
      Path (arc l (src d) (dst d)) p k → p 0 = x → p k ∈ xs := by
  refine ⟨words (alphabet (prod a a) d) x.length,?_⟩
  intro p k hp hx
  apply words_complete
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    have he := (hp k (Nat.lt_succ_self k)).2.2
    have eq : (p k).length = (p (k+1)).length := by
      rcases he with he|he
      · simpa using congrArg List.length he
      · simpa using congrArg List.length he.symm
    rw [←eq]
    exact ih (fun i hi => hp i (by omega))

#print axioms preserve
#print axioms common_color
#print axioms finiteLayer
end PortsTrace
