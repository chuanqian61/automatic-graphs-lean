import WideEnd
import RawMerge
import JCompiler

namespace FixedSource
open A07Standard Machines RawDegree RawGrammar RevTape RawAssembly RawMerge PortsTrace
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))

theorem packet_first (b z : ℕ) :
    (packet S b z).map Prod.fst = row (wide S .up b z) := by
  rw [wide_header]; simp [packet,Function.comp_def,pairAt]

theorem packet_second (b z : ℕ) :
    (packet S b z).map Prod.snd = List.replicate (wide S .up b z).size .blank := by
  rw [packet,←wide_header,List.map_map]
  simp [Function.comp_def,pairAt,List.map_const',weak_size _ (wide_weak ..)]

theorem initial_ok (d : DFA (Pair Q)) (b : ℕ) (x y : List (Sym Q)) :
    original S d b x y ↔ ∃ k u r s, trueI S b u ∧ runs d r s ∧
      x=List.replicate k .blank ++ row u ++ r ∧ y=List.replicate (k+u.size) .blank ++ s := by
  constructor
  · rintro ⟨h,k,z,v,he,hv⟩
    obtain ⟨h1,h2⟩ := zip_maps x y h
    rw [he] at h1 h2
    refine ⟨k,_,_,_,⟨z,rfl⟩,⟨_,hv,rfl,rfl⟩,?_,?_⟩
    · simpa only [List.map_append,List.map_replicate,packet_first] using h1.symm
    · rw [add_rep];simpa only [List.map_append,List.map_replicate,packet_second] using h2.symm
  · rintro ⟨k,_,_,_,⟨z,rfl⟩,⟨v,hv,rfl,rfl⟩,rfl,rfl⟩
    let w : List (Pair Q) := List.replicate k (.blank,.blank) ++ packet S b z ++ v
    have h : original S d b (w.map Prod.fst) (w.map Prod.snd) :=
      ⟨by simp,k,z,v,zip_eq w,hv⟩
    rw [add_rep]
    simpa only [w,List.map_append,List.map_replicate,packet_first,packet_second] using h

def suffixD (j : DFA (Pair Q)) := rest a j (endTest S a) (merged S a)

theorem scanner_ok {j : DFA (Pair Q)} (hj : Middle (tape S) j) (b : ℕ) (x y : List (Sym Q)) :
    original S (suffixD S a j) b x y ↔ WideRaw S b x y := by
  have he : ∀ u, good u → (acc (endTest S a) (row u) ↔ anyZ S u) :=
    fun u hu => endTest_weak S a u (good_weak hu)
  simp only [initial_ok,suffixD,rest,runs_cat,chunks_ok _ _ (s:=seed S 0) he hj,
    last_ok _ _ he hj,diag_ok,endTest_ok,batch_ok]
  constructor
  · rintro ⟨k,u,_,_,hu,⟨_,_,_,_,⟨xs,vs,h,ho,rfl,rfl⟩,
      ⟨_,_,_,_,⟨z,v,hv,hz,rfl,rfl⟩,⟨_,_,_,_,⟨⟨t,ht,rfl⟩,hy⟩,⟨ts,bs,hb,rfl,rfl⟩,rfl,rfl⟩,
      rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
    subst_vars
    have hn : ∀ r ∈ u::xs, ¬anyZ S r := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · obtain ⟨n,rfl⟩ := hu
        rintro ⟨c,p,h⟩
        cases h
      · exact ho _ hr
    refine ⟨_,_,.pack k u z t xs (vs++[v]) ts bs hu hz ht hn (jointSnoc h hv) hb,?_,?_⟩ <;>
      simp only [encode,padWord,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
        List.append_assoc,List.replicate_zero]
  · rintro ⟨u,v,h,rfl,rfl⟩
    cases h with
    | pack k u z t xs ys ts bs hu hz ht ho h hb =>
      obtain ⟨vs,v,rfl,h',hv⟩ := unSnoc h
      refine ⟨k,u,_,_,hu,⟨_,_,_,_,⟨xs,vs,h',fun r hr => ho _ (List.mem_cons_of_mem _ hr),rfl,rfl⟩,
        ⟨_,_,_,_,⟨z,v,hv,hz,rfl,rfl⟩,⟨_,_,_,_,⟨⟨t,ht,rfl⟩,rfl⟩,⟨ts,bs,hb,rfl,rfl⟩,rfl,rfl⟩,
        rfl,rfl⟩,rfl,rfl⟩,?_,?_⟩ <;>
        simp only [encode,padWord,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
          List.append_assoc,List.replicate_zero]

variable (q : Table (FoldedTape.State Q)) (g : Table (FoldedTape.Cell TapeAlphabet))
def suffix := suffixD S a (JCompiler.scanner q g (tape S))

theorem exact_raw (b : ℕ) (x y : List (Sym Q)) :
    original S (suffix S a q g) b x y ↔ WideRaw S b x y :=
  scanner_ok S a (JCompiler.scanner_ok q g (tape S)) b x y

variable [DecidableEq (Pair Q)]
theorem exact_ports (b : ℕ) (x y : List (Sym Q)) :
    PortsRC.port (choose S (suffix S a q g) a b)
      (src (combined S (suffix S a q g))) (dst (combined S (suffix S a q g))) x y ↔
      WideRaw S b x y := (port_iff ..).trans (exact_raw ..)

theorem all_edges (x y : List (Sym Q)) :
    FixedBlocks.sameLengthEdge (combined S (suffix S a q g)) x y ↔ ∃ b, WideRaw S b x y := by
  simp only [FixedBlocks.sameLengthEdge,combined,PortsFront.exact_front,packet_exact,←exact_raw S a q g,original]
  constructor
  · rintro ⟨h,k,b,z,v,he,hv⟩;exact ⟨b,h,k,z,v,he,hv⟩
  · rintro ⟨b,h,k,z,v,he,hv⟩;exact ⟨h,k,b,z,v,he,hv⟩

theorem regular_iff (b : ℕ) :
    regularColor (choose S (suffix S a q g) a b)
      (PortsRC.arcs a (src (combined S (suffix S a q g))) (dst (combined S (suffix S a q g)))) ↔
      ∃ cs, PortsRC.cover (universal (Sym Q)) (WideRaw S b) cs := by
  rw [fixed_color]
  have he : original S (suffix S a q g) b = WideRaw S b := by
    funext x y; exact propext (exact_raw ..)
  rw [he]

#print axioms exact_raw
#print axioms all_edges
#print axioms regular_iff
end FixedSource
