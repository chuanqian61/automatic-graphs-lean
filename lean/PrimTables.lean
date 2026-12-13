import PrimDFA
import NoPadding

namespace PrimDFA
set_option maxHeartbeats 1000000
open Machines FixedBlocks

noncomputable def finiteTable (t : Table A) : Fintype A :=
  letI := t.eq; Fintype.ofList t.values t.all

noncomputable def primTable (t : Table A) : Primcodable A :=
  letI := finiteTable t; Primcodable.ofEquiv (Fin (Fintype.card A)) (Fintype.equivFin A)
end PrimDFA
