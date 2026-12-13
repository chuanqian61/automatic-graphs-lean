import PrimTables

namespace PrimDFA
open Machines PrimWire

def asFamily (a : Table A) : Family Flat A Nat :=
  ⟨fun f => List.range (f.1+1), start,
    fun f s x => next f (s,alphabetIndex a x),
    fun f q => f.2.2.2[q]?.getD false,
    fun _ => List.mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_succ _)),
    fun _ _ _ _ => List.mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_succ _))⟩

theorem imageFamily_prim [Primcodable A] (a : Table A) : FirstOrder (asFamily a) := by
  letI : Fintype A := finiteTable a
  letI : Finite A := Finite.of_fintype _
  refine ⟨Primrec.list_range.comp (Primrec.succ.comp Primrec.fst),start_prim,?_,?_⟩
  · exact next_prim.comp (Primrec.fst.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair ((Primrec.dom_fintype (alphabetIndex a)).comp Primrec.snd))
  · exact (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd) (Primrec.const false)).to₂

def imageFamily_sim (a : Table A) (p : Flat) :
    Simulates (asFamily a) (fun x => deserializeDFA a (asImage x)) p :=
  ⟨fun n q => n = q.val, rfl, fun x y _ h => by subst x; rfl,
    fun x y h => by subst x; rfl⟩

end PrimDFA
