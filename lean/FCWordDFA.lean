import FCSlotDFA

namespace FCWordDFA
open Machines RawScanners TapePatterns FCRawSwitch FCSlotDFA FCSegments
variable {A : Type}

def pack : Option A × Option A → Option (A × A)
  | (some a, some b) => some (a,b)
  | _ => none

def unpack (p : Option (A × A)) := (p.map Prod.fst,p.map Prod.snd)
def aligned (p : Option A × Option A) := p.1.isSome == p.2.isSome

theorem splitPair (x y : List (Option A)) (d : DFA (Option (A × A))) :
    acc (NoPadding.rejectPads (conj (allBy aligned) (preMap d pack))) (zipPad x y) ↔
    ∃ z : List (Option (A × A)), x = z.map (Option.map Prod.fst) ∧
      y = z.map (Option.map Prod.snd) ∧ acc d z := by
  rw [NoPadding.padded_accept,both,allBy_correct,preMap_ok]
  constructor
  · rintro ⟨hl,ha,hd⟩
    have hu : ((x.zip y).map pack).map unpack = x.zip y := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (x.zip y)]
      apply List.map_inj_left.mpr
      rintro ⟨a,b⟩ hab
      have h := ha _ hab
      cases a <;> cases b <;> simp_all [aligned,pack,unpack]
    refine ⟨_,?_,?_,hd⟩
    · conv => lhs; rw [← List.map_fst_zip (Nat.le_of_eq hl)]
      exact congrArg (List.map Prod.fst) hu.symm |>.trans (by rw [List.map_map]; rfl)
    · conv => lhs; rw [← List.map_snd_zip (Nat.le_of_eq hl.symm)]
      exact congrArg (List.map Prod.snd) hu.symm |>.trans (by rw [List.map_map]; rfl)
  · rintro ⟨z,rfl,rfl,hz⟩
    have hx : (z.map (Option.map Prod.fst)).zip (z.map (Option.map Prod.snd)) = z.map unpack := by
      clear hz
      induction z with
      | nil => rfl
      | cons a z ih => simp only [List.zip_cons_cons,List.map_cons,ih]; rfl
    rw [hx]
    change _ ∧ (∀ p ∈ z.map unpack, aligned p = true) ∧ acc d ((z.map unpack).map pack)
    refine ⟨by simp,?_,?_⟩
    · intro p hp
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
      cases a <;> rfl
    · have hh : pack ∘ (@unpack A) = id := by funext a; cases a <;> rfl
      simpa only [List.map_map,hh,List.map_id] using hz

theorem map_encode {B : Type} (f : A → B) (xs : List (List A)) :
    (encode xs).map (Option.map f) = encode (xs.map (List.map f)) := by
  simp [encode,List.map_flatMap,List.flatMap_map,Function.comp_def]

variable (D : Source A) (eligible : A → Bool)
abbrev Raw (A : Type) := List (Option (Cell A))
def dom := build (slotDFA D eligible) (voidDFA) false
def edge := NoPadding.rejectPads (conj (allBy aligned)
  (preMap (build (passDFA D eligible) (changed D) true) pack))
def letters := Machines.optionTable (Machines.prod (alphabet D) Machines.boolTable)
def columns := Machines.prod (Machines.optionTable (letters D)) (Machines.optionTable (letters D))
def images : DFAImage × DFAImage :=
  (serializeDFA (letters D) (dom D eligible),serializeDFA (columns D) (edge D eligible))

def IsVertex (x : Raw A) :=
  ∃ xs, x = encode xs ∧ xs ≠ [] ∧ ∀ s ∈ xs, Good D eligible s
def differs (w : Duo A) : Bool := by
  letI := (alphabet D).eq
  exact decide (base (left w) ≠ base (right w))
theorem differs_iff (w : Duo A) : differs D w = true ↔ base (left w) ≠ base (right w) := by
  simp [differs]
theorem changed_eq :
    (fun w => (changed D).out (List.foldl (changed D).step (changed D).init w)) = differs D := by
  funext w
  exact Bool.eq_iff_iff.mpr ((changed_ok D w).trans (differs_iff D w).symm)

def IsEdge (x y : Raw A) :=
  ∃ ws : List (Duo A), x = encode (ws.map left) ∧ y = encode (ws.map right) ∧
    ws ≠ [] ∧ (∀ w ∈ ws, Pass D eligible w) ∧
    (ws.filter (differs D)).length % 2 = 1

theorem vertex_exact (x : Raw A) :
    acc (deserializeDFA (letters D) (images D eligible).1) x ↔ IsVertex D eligible x := by
  simp [images,serialize_recognizes,dom,exact_accept,slot_ok,IsVertex]

theorem edge_exact (x y : Raw A) :
    acc (deserializeDFA (columns D) (images D eligible).2) (zipPad x y) ↔ IsEdge D eligible x y := by
  simp only [images,serialize_recognizes,edge,splitPair,exact_accept,pair_ok,oddCount,changed_eq,
    forall_const,true_implies,beq_iff_eq]
  constructor
  · rintro ⟨_,rfl,rfl,ws,rfl,hne,hp,ho⟩
    exact ⟨ws,map_encode _ _,map_encode _ _,hne,hp,ho⟩
  · rintro ⟨ws,rfl,rfl,hne,hp,ho⟩
    exact ⟨encode ws,(map_encode _ _).symm,(map_encode _ _).symm,ws,rfl,hne,hp,ho⟩

#print axioms vertex_exact
#print axioms edge_exact
end FCWordDFA
