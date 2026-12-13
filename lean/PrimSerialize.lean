import PrimParse

namespace PrimSerialize
open NatCodec
open PrimParse (Bits Flat flatCodec toImage)

theorem repeatTrue (n : Nat) :
    (List.range n).map (fun _ => true) = List.replicate n true := by
  change (List.range n).map (Function.const Nat true) = _
  rw [List.map_const, List.length_range]

theorem natPut : Primrec NatCodec.nat.put := by
  have h : Primrec (fun n : Nat => (List.range n).map (fun _ => true)) :=
    Primrec.list_map Primrec.list_range (Primrec.const true).to₂
  exact (Primrec.list_append.comp h (Primrec.const [false])).of_eq (fun n => by
    rw [repeatTrue]; rfl)

theorem boolPut : Primrec NatCodec.bool.put :=
  Primrec.list_cons.comp Primrec.id (Primrec.const [])

theorem prodPut [Primcodable A] [Primcodable B] (a : Codec A) (b : Codec B)
    (ha : Primrec a.put) (hb : Primrec b.put) : Primrec (prod a b).put :=
  Primrec.list_append.comp (ha.comp Primrec.fst) (hb.comp Primrec.snd)

theorem listPut [Primcodable A] (a : Codec A) (ha : Primrec a.put) :
    Primrec (NatCodec.list a).put := by
  have hm : Primrec (fun xs : List A => xs.flatMap a.put) :=
    (Primrec.list_flatten.comp (Primrec.list_map Primrec.id (ha.comp Primrec.snd).to₂)).of_eq
      (fun _ => List.flatMap_def.symm)
  exact Primrec.list_append.comp (natPut.comp Primrec.list_length) hm

theorem flatPut : Primrec flatCodec.put :=
  prodPut _ _ natPut <| prodPut _ _ natPut <| prodPut _ _
    (listPut _ (listPut _ natPut)) (listPut _ boolPut)

def encodePair (x : Flat × Flat) : Nat := number (prod flatCodec flatCodec) x

theorem encodePair_prim : Primrec encodePair :=
  PrimCodec.pack_prim.comp (prodPut _ _ flatPut flatPut)

theorem encodePair_computable : Computable encodePair := encodePair_prim.to_comp

theorem encodePair_exact (a b : Flat) :
    encodePair (a,b) = number (prod image image) (toImage a,toImage b) := rfl

theorem encodeGraph_exact (a b : Flat) :
    encodePair (a,b) = graphNumber ⟨toImage a,toImage b⟩ := rfl

end PrimSerialize
