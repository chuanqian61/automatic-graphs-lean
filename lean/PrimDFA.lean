import PrimTabulate
import FixedBlocks

namespace PrimDFA
open Machines PrimWire

structure Family (P A S : Type) where
  states : P → List S
  start : P → S
  step : P → S → A → S
  out : P → S → Bool
  start_mem : ∀ p, start p ∈ states p
  step_mem : ∀ p s, s ∈ states p → ∀ a, step p s a ∈ states p

class FirstOrder [Primcodable P] [Primcodable A] [Primcodable S] (f : Family P A S) : Prop where
  states : Primrec f.states
  start : Primrec f.start
  step : Primrec (fun x : (P × S) × A => f.step x.1.1 x.1.2 x.2)
  out : Primrec₂ f.out

def castFamily [DecidableEq S] (f : Family P A S) (p : P) : DFA A :=
  ⟨{s : S // s ∈ f.states p},
    ⟨(f.states p).attach, List.mem_attach _, inferInstance⟩,
    ⟨f.start p,f.start_mem p⟩,fun s a => ⟨f.step p s.val a,f.step_mem p _ s.property a⟩,
    fun s => f.out p s.val⟩

theorem cast_correct [DecidableEq S] (f : Family P A S) (p : P) (w : List A) :
    acc (castFamily f p) w ↔ f.out p (w.foldl (f.step p) (f.start p)) = true := by
  have h (s : (castFamily f p).S) :
      (w.foldl (castFamily f p).step s).val = w.foldl (f.step p) s.val := by
    induction w generalizing s with
    | nil => rfl
    | cons a l ih => exact ih _
  unfold acc
  change f.out p (w.foldl (castFamily f p).step (castFamily f p).init).val = true ↔ _
  rw [h]
  rfl

def asWire [DecidableEq S] (f : Family P A S) (alpha : Table A) :=
  PrimTabulate.tabulate f.states alpha.values f.start f.step f.out

theorem wire_prim [Primcodable P] [Primcodable A] [Primcodable S] [DecidableEq S]
    (f : Family P A S) [h : FirstOrder f] (alpha : Table A) : Primrec (asWire f alpha) :=
  PrimTabulate.tabulate_prim h.states h.start h.step h.out

theorem wire_correct [DecidableEq S] (f : Family P A S) (alpha : Table A) (p : P) (w : List A) :
    acc (deserializeDFA alpha (asImage (asWire f alpha p))) w ↔ acc (castFamily f p) w :=
  (PrimTabulate.recognition _ _ _ _ _ _ (f.start_mem p) (f.step_mem p) w).trans
    (cast_correct f p w).symm

structure Simulates (f : Family P A S) (d : P → DFA A) (p : P) where
  relate : S → (d p).S → Prop
  init : relate (f.start p) (d p).init
  step : ∀ x y a, relate x y → relate (f.step p x a) ((d p).step y a)
  out : ∀ x y, relate x y → f.out p x = (d p).out y

theorem sim_correct [DecidableEq S] (f : Family P A S) (d : P → DFA A) (p : P)
    (h : Simulates f d p) (w : List A) : acc (castFamily f p) w ↔ acc (d p) w := by
  have hf (x : S) (y : (d p).S) (hs : h.relate x y) :
      h.relate (w.foldl (f.step p) x) (w.foldl (d p).step y) := by
    induction w generalizing x y with
    | nil => exact hs
    | cons a w ih => exact ih _ _ (h.step _ _ a hs)
  rw [cast_correct, h.out _ _ (hf _ _ h.init)]
  rfl

def static (P : Type) (d : DFA A) : Family P A d.S :=
  ⟨fun _ => d.tab.values, fun _ => d.init, fun _ => d.step, fun _ => d.out,
    fun _ => d.tab.all _, fun _ _ _ _ => d.tab.all _⟩

instance static_prim [Primcodable P] [Primcodable A] (d : DFA A) [Primcodable d.S]
    [Finite (d.S × A)] [Finite d.S] : FirstOrder (static P d) :=
  ⟨Primrec.const _,Primrec.const _, (Primrec.dom_fintype (fun x : d.S × A => d.step x.1 x.2)).comp
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd),
    ((Primrec.dom_fintype d.out).comp Primrec.snd).to₂⟩

def static_sim (d : DFA A) (p : P) : Simulates (static P d) (fun _ => d) p :=
  ⟨Eq,rfl,fun _ _ _ h => h ▸ rfl,fun _ _ h => h ▸ rfl⟩

def remap (f : Family P A S) (g : B → A) : Family P B S :=
  ⟨f.states, f.start,fun p s b => f.step p s (g b), f.out, f.start_mem,
    fun p s h b => f.step_mem p s h (g b)⟩

theorem remap_prim [Primcodable P] [Primcodable A] [Primcodable B] [Primcodable S]
    (f : Family P A S) [h : FirstOrder f] (g : B → A) (hg : Primrec g) : FirstOrder (remap f g) :=
  ⟨h.states,h.start,h.step.comp (Primrec.fst.pair (hg.comp Primrec.snd)),h.out⟩

def remapSim (f : Family P A S) (d : P → DFA A) (p : P) (g : B → A) (h : Simulates f d p) :
    Simulates (remap f g) (fun z => ⟨_,(d z).tab,(d z).init,fun s b => (d z).step s (g b),(d z).out⟩) p :=
  ⟨h.relate,h.init,fun x y b => h.step x y (g b),h.out⟩

def merge (f : Family P A S) (g : Family P A T) (b : Bool → Bool → Bool) : Family P A (S × T) :=
  ⟨fun p => (f.states p).flatMap (fun s => (g.states p).map (fun t => (s,t))),
    fun p => (f.start p,g.start p), fun p s a => (f.step p s.1 a,g.step p s.2 a),
    fun p s => b (f.out p s.1) (g.out p s.2),
    fun p => List.mem_flatMap.mpr ⟨_,f.start_mem p,List.mem_map.mpr ⟨_,g.start_mem p,rfl⟩⟩,
    fun p s hs a => by
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hs
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact List.mem_flatMap.mpr ⟨_,f.step_mem p u hu a,List.mem_map.mpr ⟨_,g.step_mem p v hv a,rfl⟩⟩⟩

instance merge_prim [Primcodable P] [Primcodable A] [Primcodable S] [Primcodable T]
    (f : Family P A S) (g : Family P A T) [hf : FirstOrder f] [hg : FirstOrder g]
    (b : Bool → Bool → Bool) : FirstOrder (merge f g b) := by
  have hlist : Primrec (fun p : P × S => (g.states p.1).map (fun z => (p.2,z))) :=
    Primrec.list_map (hg.states.comp Primrec.fst) ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂
  refine ⟨Primrec.list_flatMap hf.states hlist.to₂,hf.start.pair hg.start,?_,?_⟩
  · exact (hf.step.comp (((Primrec.fst.comp Primrec.fst).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)).pair
      (hg.step.comp (((Primrec.fst.comp Primrec.fst).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd))
  · exact ((Primrec.dom_bool₂ b).comp
      (hf.out.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (hg.out.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂

def mergeDFA (f g : DFA A) (b : Bool → Bool → Bool) : DFA A :=
  ⟨_,prod f.tab g.tab,(f.init,g.init),fun s a => (f.step s.1 a,g.step s.2 a),
    fun s => b (f.out s.1) (g.out s.2)⟩

def mergeSim (f : Family P A S) (g : Family P A T) (d e : P → DFA A) (p : P) (b : Bool → Bool → Bool)
    (hf : Simulates f d p) (hg : Simulates g e p) :
    Simulates (merge f g b) (fun k => mergeDFA (d k) (e k) b) p :=
  ⟨fun x y => hf.relate x.1 y.1 ∧ hg.relate x.2 y.2, ⟨hf.init,hg.init⟩,
    fun _ _ a h => ⟨hf.step _ _ a h.1,hg.step _ _ a h.2⟩,
    fun _ _ h => congrArg₂ b (hf.out _ _ h.1) (hg.out _ _ h.2)⟩

end PrimDFA
