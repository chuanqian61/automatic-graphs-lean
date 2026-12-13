import FCComplete
import PrimImageFamily
import PrimPad
namespace FCNormalize
open Machines SerializedReductions RawScanners PrimDFA PrimWire FCComplete FCUniversalLift
set_option maxHeartbeats 130000

abbrev Input := Flat × Flat
abbrev Col := Bool × Bool
def liftPair (p : Col) : PadPair Bool := (some p.1,some p.2)

def indexBy {I J A S : Type} (f : Family J A S) (r : I → J) : Family I A S :=
  ⟨fun p => f.states (r p),fun p => f.start (r p),fun p => f.step (r p),
    fun p => f.out (r p),fun p => f.start_mem (r p),fun p => f.step_mem (r p)⟩

theorem indexBy_pr {I J A S : Type} [Primcodable I] [Primcodable J] [Primcodable A] [Primcodable S]
    {f : Family J A S} {r : I → J} (hf : FirstOrder f) (hr : Primrec r) :
    FirstOrder (indexBy f r) := by
  have h : Primrec (fun x : (I × S) × A => ((r x.1.1, x.1.2),x.2)) :=
    ((hr.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd
  exact ⟨hf.states.comp hr,hf.start.comp hr,hf.step.comp h,
    (hf.out.comp (hr.comp Primrec.fst) Primrec.snd).to₂⟩

def select {A : Type} (a : Table A) (r : Input → Flat) (k : Col → A) :
    Family Input Col ℕ := indexBy (remap (asFamily a) k) r

theorem select_pr {A : Type} [Primcodable A] (a : Table A) (r : Input → Flat) (k : Col → A)
    (hr : Primrec r) : FirstOrder (select a r k) := by
  letI : FirstOrder (asFamily a) := imageFamily_prim a
  have hf := remap_prim (asFamily a) k (Primrec.dom_fintype _)
  exact indexBy_pr hf hr

def parse (p : Input) : GraphImage := ⟨asImage p.1,asImage p.2⟩
def product := merge (select binaryPairs Prod.snd liftPair)
   (merge (select Machines.boolTable Prod.fst Prod.fst) (select Machines.boolTable Prod.fst Prod.snd)
     (· && ·)) (· && ·)
def filtered (g : GraphImage) :=
  conj (preMap (edge g) liftPair)
    (conj (preMap (vertex g) Prod.fst) (preMap (vertex g) Prod.snd))
def wire := asWire (padd product) binaryPairs
def trimmed (p : Input) : GraphImage := ⟨asImage p.1,asImage (wire p)⟩

theorem wire_pr : Primrec wire := by
  letI hl := select_pr Machines.boolTable Prod.fst Prod.fst Primrec.fst
  letI hr := select_pr Machines.boolTable Prod.fst Prod.snd Primrec.fst
  letI he := select_pr binaryPairs Prod.snd liftPair Primrec.snd
  haveI : FirstOrder product := by unfold product; infer_instance
  letI := padd_prim product Machines.boolTable
  exact wire_prim (padd product) binaryPairs

def selectSim {A : Type} (a : Table A) (r : Input → Flat) (k : Col → A) (p : Input) :
    Simulates (select a r k) (fun j => preMap (deserializeDFA a (asImage (r j))) k) p :=
  ⟨fun n q => n = q.val,rfl,fun x y _ h => by subst x; rfl,fun x y h => by subst x; rfl⟩

def simulate (p : Input) : Simulates product (fun j => filtered (parse j)) p :=
  mergeSim _ _ _ _ p (· && ·) (selectSim binaryPairs Prod.snd liftPair p)
    (mergeSim _ _ _ _ p (· && ·) (selectSim Machines.boolTable Prod.fst Prod.fst p)
      (selectSim Machines.boolTable Prod.fst Prod.snd p))

theorem exact_edge (p : Input) (w : List (PadPair Bool)) :
    acc (edge (trimmed p)) w ↔ acc (NoPadding.rejectPads (filtered (parse p))) w :=
  (wire_correct (padd product) binaryPairs p w).trans
    (sim_correct _ _ _ (paddSim product (fun j => filtered (parse j)) p (simulate p)) w)

theorem endpoints (p : Input) (x y : List Bool) :
    acc (edge (trimmed p)) (zipPad x y) ↔ x.length = y.length ∧
    acc (edge (parse p)) (zipPad x y) ∧ acc (vertex (parse p)) x ∧ acc (vertex (parse p)) y := by
  rw [exact_edge, NoPadding.padded_accept]
  apply and_congr_right
  intro h
  unfold filtered
  rw [both,both,preMap_ok,preMap_ok,preMap_ok,List.map_fst_zip h.le,List.map_snd_zip h.symm.le]
  exact and_congr (iff_of_eq (congrArg (acc (edge (parse p))) (FCTapeAdapter.unpad x y h))) Iff.rfl

theorem normalize (p : Input) (r e : ℕ) (h : Profile r e (parse p)) :
    Profile r e (trimmed p) ∧ (finiteColor (vertex (trimmed p)) (edge (trimmed p)) ↔
      finiteColor (vertex (parse p)) (edge (parse p))) := by
  have hed : Adj (trimmed p) = Adj (parse p) := by
    funext x y
    apply propext
    rw [Adj,Adj,endpoints]
    exact ⟨fun h => h.2.1,fun t => ⟨h.equalLength _ _ t,t,x.property,y.property⟩⟩
  have qeq (q : ℕ) : Proper (trimmed p) q ↔ Proper (parse p) q := by
    apply exists_congr
    intro c
    constructor
    · exact fun hh x y hx hy ht => hh _ _ hx hy
        ((endpoints p _ _).mpr ⟨h.equalLength _ _ ht,ht,hx,hy⟩)
    · exact fun hh x y hx hy ht => hh _ _ hx hy ((endpoints p _ _).mp ht).2.1
  refine ⟨⟨fun x y ht => ((endpoints p x y).mp ht).1,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [hed]; exact h.symm
  · rw [hed]; exact h.irreflexive
  · rw [hed]; exact h.odd
  · rw [hed]; exact h.clique
  · intro hfin q; exact (qeq q).trans (h.finite q)
  · intro hi q; exact fun t => h.infinite hi q ((qeq q).mp t)
  · exact exists_congr fun k => qeq (k+1)

end FCNormalize
#print axioms FCNormalize.normalize
#print axioms FCNormalize.wire_pr
