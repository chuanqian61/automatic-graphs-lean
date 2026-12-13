import PrimTables

namespace PrimDFA
set_option maxHeartbeats 900000
open Machines

def padDecode (x : PadPair A) : Option (A × A) :=
  match x with | (some a,some b) => some (a,b) | _ => none

def padd (f : Family P (A × A) S) : Family P (PadPair A) (Option S) := by
  refine ⟨fun p => none :: (f.states p).map some,fun p => some (f.start p),
    fun p s x => s.bind (fun r => (padDecode x).map (f.step p r)),
    fun p s => s.elim false (f.out p),?_,?_⟩
  · intro p
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,f.start_mem p,rfl⟩)
  · intro p s h x
    cases s with
    | none => exact List.mem_cons_self
    | some r =>
      have hr : r ∈ f.states p := by simpa using h
      cases hx : padDecode x with
      | none =>
        change (padDecode x).map (f.step p r) ∈ _
        rw [hx]
        exact List.mem_cons_self
      | some y =>
        change (padDecode x).map (f.step p r) ∈ _
        rw [hx]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,f.step_mem _ _ hr y,rfl⟩)

theorem padd_prim [Primcodable P] [Primcodable A] [Primcodable S]
    (f : Family P (A × A) S) [h : FirstOrder f] (a : Table A) : FirstOrder (padd f) := by
  letI : Fintype (PadPair A) := finiteTable (prod (optionTable a) (optionTable a))
  letI : Finite (PadPair A) := Finite.of_fintype _
  refine ⟨Primrec.list_cons.comp (Primrec.const none)
      (Primrec.list_map h.states (Primrec.option_some.comp Primrec.snd).to₂),
    Primrec.option_some.comp h.start,?_,?_⟩
  · let I := (P × Option S) × PadPair A
    have hd : Primrec (fun z : I × S => padDecode z.1.2) :=
      (Primrec.dom_fintype (padDecode (A := A))).comp (Primrec.snd.comp Primrec.fst)
    have hm : Primrec (fun z : (I × S) × (A × A) => f.step z.1.1.1.1 z.1.2 z.2) :=
      h.step.comp (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    exact Primrec.option_bind (Primrec.snd.comp Primrec.fst) (Primrec.option_map hd hm.to₂).to₂
  · have hm : Primrec (fun z : (P × Option S) × S => f.out z.1.1 z.2) :=
      h.out.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    change Primrec (fun z : P × Option S => (padd f).out z.1 z.2)
    exact (Primrec.option_casesOn Primrec.snd (Primrec.const false) hm.to₂).of_eq (fun z => by cases z.2 <;> rfl)

def paddSim (f : Family P (A × A) S) (d : P → DFA (A × A)) (p : P)
    (h : Simulates f d p) : Simulates (padd f) (fun z => NoPadding.rejectPads (d z)) p := by
  let R : Option S → Option (d p).S → Prop :=
    fun x y => match x,y with
      | none,none => True
      | some x,some y => h.relate x y
      | _,_ => False
  refine ⟨R,h.init,?_,?_⟩
  · rintro (_|x) (_|y) ⟨a,b⟩ hxy <;> try contradiction
    · cases a <;> cases b <;> exact True.intro
    · cases a <;> cases b
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · exact h.step _ _ _ hxy
  · rintro (_|x) (_|y) hxy <;> try contradiction
    · rfl
    · exact h.out _ _ hxy

end PrimDFA
