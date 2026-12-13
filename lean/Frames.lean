import Transfer
namespace Frames
open Slots History Transfer
variable {C : Type}

-- A row of slots with actual capacities, finitely indexed by 0,...,width-1.
-- Values of functions past width cannot affect any legal edge or vertex.
structure Packed (C : Type) where
  body : Slots.Row C
  cap : Nat → Nat

def vertex (size : C → Nat) (I : C → Prop) (x : Packed C) :=
  Legal I x.body ∧ ∀ i, i < x.body.width → size (x.body.atSlot i) ≤ x.cap i

def edge (R : C → C → Prop) (x y : Packed C) :=
  Adj R x.body y.body ∧ ∀ i, i < x.body.width → x.cap i = y.cap i

def has (size : C → Nat) (I : C → Prop) (R : C → C → Prop) (k : Nat) :=
  ∃ l : List (Packed C), l.length=k ∧ (∀ x ∈ l, vertex size I x) ∧ l.Pairwise (edge R)

theorem maxRow (s : C → Nat) (x : Slots.Row C) (n : Nat) :
    ∃ b, ∀ i, i<n → s (x.atSlot i) ≤ b := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+s (x.atSlot n),?_⟩
    intro i hi
    by_cases h : i=n
    · subst i; omega
    · have := hb i (by omega)
      omega
theorem common (s : C → Nat) (l : List (Slots.Row C)) :
    ∃ b, ∀ x ∈ l, ∀ i, i<x.width → s (x.atSlot i) ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := maxRow s x x.width
    refine ⟨a+b,?_⟩
    intro y hy i hi
    rcases List.mem_cons.mp hy with rfl|hm
    · have := hb i hi; omega
    · have := ha y hm i hi; omega

theorem pad_iff (s : C → Nat) (I : C → Prop) (R : C → C → Prop) (k : Nat) :
    has s I R k ↔ Slots.Clique I R k := by
  constructor
  · rintro ⟨l,hl,hv,he⟩
    refine ⟨l.map Packed.body,by simp [hl],?_,?_⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact (hv u hu).1
    · exact he.map _ (fun _ _ h => h.1)
  · rintro ⟨l,hl,hv,he⟩
    obtain ⟨w,hw⟩ := common s l
    let add := fun x : Slots.Row C => Packed.mk x (fun _ => w)
    refine ⟨l.map add,by simp [hl],?_,?_⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact ⟨hv _ hu,hw _ hu⟩
    · exact he.map _ (fun _ _ h => ⟨h,fun _ _ => rfl⟩)

theorem padded_exact (s : C → Nat) (I : C → Prop) (R : C → C → Prop) (n : Nat) :
    has s I R (n+1) ↔ Walk I R n := (pad_iff _ _ _ _).trans (equivalence _ _ _)

theorem bcl (size : C → Nat) (s : C) (R : C → C → Prop)
    (det : ∀ a b c, R a b → R a c → b=c) :
    (∃ k, ∀ n, has size (· = s) R n → n ≤ k) ↔ ∃ t, TerminalAt R s t := by
  simp only [pad_iff]
  exact (reduction s R det).1

-- Always possible with a partial deterministic transition function.
def step (d : C → Option C) (a b : C) := d a = some b
theorem functional (d : C → Option C) : ∀ a b c, step d a b → step d a c → b=c :=
  fun _ _ _ h k => Option.some.inj (h.symm.trans k)

def run (d : C → Option C) (s : C) : Nat → Option C
  | 0 => some s
  | n+1 => (d s).bind (fun y => run d y n)

theorem operational (s : C) (d : C → Option C) (n : Nat) :
    can (step d) s n ↔ run d s n ≠ none := by
  induction n generalizing s with
  | zero => simp [run,can]
  | succ n ih =>
    cases hd : d s with
    | none => simp [can,step,hd,run]
    | some y => simp [can,step,hd,run,ih]

theorem simulation (size : C → Nat) (s : C) (d : C → Option C) (n : Nat) :
    has size (· = s) (step d) (n+1) ↔ run d s n ≠ none :=
  (padded_exact _ _ _ _).trans ((trace_iff _ _ _).trans (operational _ _ _))

theorem halting (size : C → Nat) (s : C) (d : C → Option C) :
    (∃ k, ∀ n, has size (· = s) (step d) n → n≤k) ↔ ∃ n, run d s n = none := by
  simp only [pad_iff,threshold,trace_iff,operational]
  exact exists_congr (fun _ => ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩)

-- A uniform family transfer lemma using predicates on indices as the decision class.
theorem hardness {A : Type} (size : C → Nat) (s : A → C) (d : A → C → Option C)
    (dec : (A → Prop) → Prop)
    (src : ¬dec (fun a => ∃ n, run (d a) (s a) n = none)) :
    ¬dec (fun a => ∃ k, ∀ n, has size (· = s a) (step (d a)) n → n≤k) := by
  have eq := funext (fun a => propext (halting size (s a) (d a)))
  rw [eq]; exact src
#print axioms simulation
#print axioms halting
#print axioms hardness
end Frames
