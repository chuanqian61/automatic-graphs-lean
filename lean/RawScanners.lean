import RawHistory
namespace RawScanners
open History Machines RawHistory
variable {A : Type}

/-- Candidate row shape state: opening delimiter, first column,
    unary clock run, zero run, accepted closing delimiter, or error. -/
inductive Shape where
  | start | first | ones | zeros | done | reject
  deriving DecidableEq

def shapeTable : Table Shape :=
  ⟨[.start,.first,.ones,.zeros,.done,.reject],by intro x; cases x <;> simp,inferInstance⟩

def shapeStep (full : Bool) : Shape → RowSymbol A b → Shape
  | .start, .start => .first
  | .first, .data _ true => .ones
  | .ones, .data _ true => .ones
  | .ones, .data _ false => if full then .reject else .zeros
  | .zeros, .data _ false => .zeros
  | .ones, .stop => .done
  | .zeros, .stop => .done
  | _, _ => .reject

def shapeMachine (full : Bool) : DFA (RowSymbol A b) :=
  ⟨Shape,shapeTable,.start,shapeStep full,fun x => decide (x = .done)⟩

def dataSymbols (cols : List ((Fin b → Option A) × Bool)) : List (RowSymbol A b) :=
  cols.map fun q => .data q.1 q.2

def checkpoints (p : (Fin b → Option A) × Bool → Prop)
    (cols : List ((Fin b → Option A) × Bool)) := ∀ c ∈ cols, p c

theorem full_fold (cols : List ((Fin b → Option A) × Bool)) :
    (dataSymbols cols).foldl (shapeStep true) Shape.ones =
    if cols.all Prod.snd then Shape.ones else Shape.reject := by
  induction cols with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c,t⟩ := a
    cases t
    · simp only [dataSymbols,List.map_cons,List.foldl_cons,shapeStep,List.all_cons,Bool.false_and]
      have aux : ∀ s : List (RowSymbol A b), s.foldl (shapeStep true) Shape.reject = Shape.reject := by
        intro s
        induction s with
        | nil => rfl
        | cons v s h => cases v <;> simpa [List.foldl_cons,shapeStep] using h
      exact aux _
    · simp only [dataSymbols,List.map_cons,List.foldl_cons,shapeStep,List.all_cons,Bool.true_and]
      exact ih

theorem full_block_cols (q : (Fin b → Option A) × Bool)
    (cols : List ((Fin b → Option A) × Bool)) :
    acc (shapeMachine true : DFA (RowSymbol A b))
      ([.start] ++ dataSymbols (q::cols) ++ [.stop]) ↔ (q::cols).all Prod.snd = true := by
  obtain ⟨c,t⟩ := q
  cases t
  · simp only [acc,shapeMachine,List.foldl_append,List.foldl_cons,List.foldl_nil,
       dataSymbols,List.map_cons,shapeStep,List.all_cons,Bool.false_and]
    have aux : ∀ s : List (RowSymbol A b), s.foldl (shapeStep true) Shape.reject = Shape.reject := by
      intro s
      induction s with
      | nil => rfl
      | cons v s h => cases v <;> simpa [List.foldl_cons,shapeStep] using h
    rw [aux]
    simp [shapeStep]
  · simp only [acc,shapeMachine,List.foldl_append,List.foldl_cons,List.foldl_nil,
       dataSymbols,List.map_cons,shapeStep,List.all_cons,Bool.true_and]
    have h := full_fold cols
    unfold dataSymbols at h
    rw [h]
    cases hh : cols.all Prod.snd <;> simp [shapeStep]

def payloadStep : Option Bool → Option A → Option Bool
  | none, _ => none
  | some true, none => some true
  | some true, some _ => none
  | some false, none => some true
  | some false, some _ => some false

theorem payload_none (xs : List (Option A)) : xs.foldl payloadStep none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem payload_sound (xs : List (Option A))
    (h : xs.foldl payloadStep (some false) ≠ none) :
    ∃ ys : List A, ∃ n : Nat, xs = ys.map some ++ List.replicate n none := by
  have onlyPad : ∀ xs : List (Option A), xs.foldl payloadStep (some true) ≠ none →
      xs = List.replicate xs.length none := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro h
      cases a with
      | none => simpa [List.replicate_succ] using congrArg (List.cons none) (ih h)
      | some x => exact (h (payload_none xs)).elim
  induction xs with
  | nil => exact ⟨[],0,rfl⟩
  | cons a xs ih =>
    cases a with
    | none =>
      refine ⟨[], xs.length+1, ?_⟩
      simpa [List.replicate_succ] using congrArg (List.cons none) (onlyPad xs h)
    | some a =>
      obtain ⟨ys,n,he⟩ := ih h
      exact ⟨a::ys,n,by simp [he]⟩

theorem payload_complete (xs : List A) (n : Nat) :
    ((xs.map some) ++ List.replicate n none).foldl payloadStep (some false) =
      some (decide (0 < n)) := by
  rw [List.foldl_append]
  have live : (xs.map some).foldl payloadStep (some false) = some false := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih
  rw [live]
  cases n with
  | zero => rfl
  | succ n =>
    have tail : (List.replicate n (none : Option A)).foldl payloadStep (some true) = some true := by
      induction n with
      | zero => rfl
      | succ n ih => simpa [List.replicate_succ,payloadStep] using ih
    simpa [List.replicate_succ,payloadStep] using tail

def padStateTable : Table (Option Bool) :=
  ⟨[none,some false,some true],by intro x; cases x with
    | none => simp
    | some b => cases b <;> simp,inferInstance⟩

def columns (f : Fin b → Option A) := (List.finRange b).map f

def rowScanner (b : Nat) (full : Bool) : DFA (RowSymbol A b) :=
  ⟨Shape × Option Bool, prod shapeTable padStateTable,(.start,some false),
   fun (s,p) a => (shapeStep full s a,
     match a with
     | .data c _ => (columns c).foldl payloadStep p
     | _ => p),
   fun (s,p) => decide (s = .done) && p.isSome⟩

theorem rowScanner_stages (b : Nat) (full : Bool) (xs : List (RowSymbol A b))
    (s : Shape) (p : Option Bool) :
    xs.foldl (rowScanner b full).step (s,p) =
      (xs.foldl (shapeStep full) s,
      (xs.flatMap fun a => match a with
        | .data c _ => columns c
        | _ => []).foldl payloadStep p) := by
  induction xs generalizing s p with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | blank => exact ih (shapeStep full s .blank) p
    | start => exact ih (shapeStep full s .start) p
    | stop => exact ih (shapeStep full s .stop) p
    | data c t =>
      simpa only [List.foldl_cons,List.flatMap_cons,List.foldl_append] using
        ih (shapeStep full s (.data c t)) ((columns c).foldl payloadStep p)

theorem fullScanner_components (q : (Fin b → Option A) × Bool)
    (cols : List ((Fin b → Option A) × Bool)) :
    acc (rowScanner b true) ([.start] ++ dataSymbols (q::cols) ++ [.stop]) ↔
      (q::cols).all Prod.snd = true ∧
      ((q::cols).flatMap (fun c => columns c.1)).foldl payloadStep (some false) ≠ none := by
  let w : List (RowSymbol A b) := [.start] ++ dataSymbols (q::cols) ++ [.stop]
  change acc (rowScanner b true) w ↔ _
  unfold acc
  rw [show (rowScanner b true).init = (Shape.start,some false) from rfl,rowScanner_stages]
  change (decide (_ = Shape.done) && (_ : Option Bool).isSome) = true ↔ _
  rw [Bool.and_eq_true]
  have h := full_block_cols q cols
  change decide (w.foldl (shapeStep true) Shape.start = Shape.done) = true ↔ _ at h
  rw [h]
  have flat : (w.flatMap fun a => match a with
      | .data c _ => columns c
      | _ => []) = (q::cols).flatMap (fun c => columns c.1) := by
    simp [w,dataSymbols,List.flatMap_map,Function.comp_def]
  rw [flat]
  cases ((q::cols).flatMap (fun c => columns c.1)).foldl payloadStep (some false) <;> simp

#print axioms payload_sound
#print axioms fullScanner_components

theorem shape_dead (full : Bool) (w : List (RowSymbol A b)) :
    w.foldl (shapeStep full) Shape.reject = Shape.reject := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simpa [shapeStep,List.foldl_cons] using ih

theorem shape_done (full : Bool) (w : List (RowSymbol A b)) :
    w.foldl (shapeStep full) Shape.done = Shape.done → w = [] := by
  cases w with
  | nil => simp
  | cons a w =>
    intro h
    have he : shapeStep full Shape.done a = Shape.reject := by cases a <;> rfl
    simp [List.foldl_cons,he,shape_dead] at h

def fullData (cols : List (Fin b → Option A)) : List (RowSymbol A b) :=
  cols.map fun c => .data c true

theorem fullTail (w : List (RowSymbol A b))
    (h : w.foldl (shapeStep true) Shape.ones = Shape.done) :
    ∃ cols, w = fullData cols ++ [.stop] := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases a with
    | blank => simp [List.foldl_cons,shapeStep,shape_dead] at h
    | start => simp [List.foldl_cons,shapeStep,shape_dead] at h
    | stop =>
      have hz := shape_done true w h
      subst w
      exact ⟨[],rfl⟩
    | data c clk =>
      cases clk
      · simp [List.foldl_cons,shapeStep,shape_dead] at h
      · obtain ⟨cs,hcs⟩ := ih h
        refine ⟨c::cs,?_⟩
        rw [hcs]
        rfl

theorem fullShape_sound (w : List (RowSymbol A b))
    (h : acc (shapeMachine true) w) :
    ∃ c cs, w = [.start] ++ fullData (c::cs) ++ [.stop] := by
  have h : w.foldl (shapeStep true) Shape.start = Shape.done := of_decide_eq_true h
  cases w with
  | nil => simp at h
  | cons a w =>
    cases a with
    | blank => simp [List.foldl_cons,shapeStep,shape_dead] at h
    | stop => simp [List.foldl_cons,shapeStep,shape_dead] at h
    | data => simp [List.foldl_cons,shapeStep,shape_dead] at h
    | start =>
      cases w with
      | nil => simp [shapeStep] at h
      | cons a w =>
        cases a with
        | blank => simp [List.foldl_cons,shapeStep,shape_dead] at h
        | stop => simp [List.foldl_cons,shapeStep,shape_dead] at h
        | start => simp [List.foldl_cons,shapeStep,shape_dead] at h
        | data c t =>
          cases t
          · simp [List.foldl_cons,shapeStep,shape_dead] at h
          · obtain ⟨cs,hcs⟩ := fullTail w h
            exact ⟨c,cs,by rw [hcs]; rfl⟩

theorem fullData_eq (cols : List (Fin b → Option A)) :
    fullData cols = dataSymbols (cols.map fun c => (c,true)) := by
  simp [fullData,dataSymbols,List.map_map,Function.comp_def]

/-- The finite scanner recognizes full-clock rows over arbitrary raw input:
    at least one data column, full unary clock, and a single payload/padding boundary. -/
theorem fullScanner_exact (w : List (RowSymbol A b)) :
    acc (rowScanner b true) w ↔
      ∃ (c : Fin b → Option A) (cs : List (Fin b → Option A)) (payload : List A) (n : Nat),
        w = [.start] ++ fullData (c::cs) ++ [.stop] ∧
        (c::cs).flatMap columns = payload.map some ++ List.replicate n none := by
  constructor
  · intro h
    have hshape : acc (shapeMachine true) w := by
      unfold acc at h
      rw [show (rowScanner b true).init = (Shape.start,some false) from rfl,rowScanner_stages] at h
      change (decide (_ = Shape.done) && (_ : Option Bool).isSome) = true at h
      rw [Bool.and_eq_true] at h
      exact h.1
    obtain ⟨c,cs,rfl⟩ := fullShape_sound w hshape
    have hh := fullScanner_components (c,true) (cs.map fun k => (k,true))
    have hp : ((c::cs).flatMap columns).foldl payloadStep (some false) ≠ none := by
      rw [fullData_eq] at h
      simpa [List.flatMap_map,Function.comp_def] using (hh.mp h).2
    obtain ⟨p,n,he⟩ := payload_sound _ hp
    exact ⟨c,cs,p,n,rfl,he⟩
  · rintro ⟨c,cs,p,n,rfl,h⟩
    rw [fullData_eq]
    apply (fullScanner_components (c,true) (cs.map fun k => (k,true))).mpr
    constructor
    · simp [List.all_map,Function.comp_def]
    · have he :
          ((c,true)::cs.map (fun k => (k,true))).flatMap (fun j => columns j.1) =
            (c::cs).flatMap columns := by simp [List.flatMap_map,Function.comp_def]
      rw [he,h,payload_complete]
      simp

#print axioms fullScanner_exact

theorem columns_length (c : Fin b → Option A) : (columns c).length = b := by
  simp [columns]

theorem columns_get (c : Fin b → Option A) (k : Fin b) :
    (columns c)[k.val]? = some (c k) := by
  rw [List.getElem?_eq_getElem (by simp [columns,k.isLt])]
  simp [columns]

theorem flatten_length (cs : List (Fin b → Option A)) :
    (cs.flatMap columns).length = cs.length * b := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [columns_length,ih,Nat.succ_mul,Nat.add_comm,Nat.add_mul]

theorem flatten_get (cs : List (Fin b → Option A)) (j : Nat) (hj : j < cs.length)
    (k : Fin b) :
    (cs.flatMap columns)[j*b+k.val]? = some (cs[j] k) := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero =>
      rw [List.flatMap_cons,List.getElem?_append_left (by simp [columns_length,k.isLt])]
      simpa using columns_get c k
    | succ j =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hj
      rw [List.flatMap_cons,List.getElem?_append_right (by simp [columns_length,Nat.succ_mul]; omega)]
      simp only [columns_length,List.getElem_cons_succ]
      have hn : (j+1)*b+k.val-b = j*b+k.val := by rw [Nat.succ_mul]; omega
      rw [hn]
      exact ih j hj

theorem encoded_columns (cs : List (Fin b → Option A)) (p : List A) (n : Nat)
    (hf : cs.flatMap columns = p.map some ++ List.replicate n none) :
    cs = (List.range cs.length).map (fun j k => p[j*b+k.val]?) := by
  apply List.ext_get (by simp)
  intro j hj hk
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range]
  funext k
  have hq := flatten_get cs j hj k
  rw [hf] at hq
  by_cases hh : j*b+k.val < p.length
  · rw [List.getElem?_append_left (by simpa using hh),List.getElem?_map,
      List.getElem?_eq_getElem hh] at hq
    rw [List.getElem?_eq_getElem hh]
    simpa using hq.symm
  · rw [List.getElem?_append_right (by simp; omega)] at hq
    have hmem : (j*b+k.val) - (p.map some).length < n := by
      rw [show (p.map some).length = p.length by simp]
      have hlen := congrArg List.length hf
      simp only [flatten_length,List.length_append,List.length_map,List.length_replicate] at hlen
      have hn : j*b+k.val < cs.length*b := by
        calc
          j*b+k.val < (j+1)*b := by simp [Nat.succ_mul,k.isLt]
          _ ≤ cs.length*b := Nat.mul_le_mul_right _ (by omega)
      omega
    rw [List.getElem?_eq_getElem (by simpa using hmem)] at hq
    simpa [List.getElem?_eq_none (by omega : p.length ≤ j*b+k.val)] using hq.symm

theorem fullScanner_encoding_sound (w : List (RowSymbol A b))
    (h : acc (rowScanner b true) w) :
    ∃ r : Row (List A), fits List.length b r ∧ r.size = r.tick+3 ∧
      w = encodeRow b r := by
  obtain ⟨c,cs,p,n,rfl,hp⟩ := fullScanner_exact w |>.mp h
  have cap : p.length ≤ (c::cs).length*b := by
    have hlen := congrArg List.length hp
    simp only [flatten_length,List.length_append,List.length_map,List.length_replicate] at hlen
    omega
  let r : Row (List A) := ⟨p,cs.length,cs.length+3⟩
  refine ⟨r,⟨Nat.le_refl _,?_⟩,rfl,?_⟩
  · simpa [r,Nat.mul_comm] using cap
  · have hcs := encoded_columns (c::cs) p n hp
    rw [show fullData (c::cs) = fullData ((List.range (cs.length+1)).map
        (fun j k => p[j*b+k.val]?)) by rw [← List.length_cons (a := c) (as := cs)] ; exact congrArg fullData hcs]
    unfold encodeRow r fullData
    simp only [List.map_map,Function.comp_def]
    have he : cs.length+3-2 = cs.length+1 := by omega
    rw [he]
    congr 1
    congr 1
    apply List.map_congr_left
    intro j hj
    have hl := List.mem_range.mp hj
    simp [hl]

#print axioms fullScanner_encoding_sound

def payloadColumns (b : Nat) (p : List A) (k : Nat) : List (Fin b → Option A) :=
  (List.range k).map (fun j t => p[j*b+t.val]?)

theorem flatten_cols (b k : Nat) (p : List A) (hp : p.length ≤ k*b) :
    (payloadColumns b p k).flatMap columns =
      p.map some ++ List.replicate (k*b-p.length) none := by
  have hlen : ((payloadColumns b p k).flatMap columns).length =
      (p.map some ++ List.replicate (k*b-p.length) none).length := by
    simp only [flatten_length,payloadColumns,List.length_map,List.length_range,List.length_append,List.length_replicate]
    omega
  apply List.ext_get hlen
  intro j hj hq
  have hj' : j < k*b := by simpa only [flatten_length,payloadColumns,List.length_map,List.length_range] using hj
  have hb : 0 < b := by cases b <;> simp_all
  have hd : j/b < k := (Nat.div_lt_iff_lt_mul hb).mpr hj'
  have hd' : j/b < (payloadColumns b p k).length := by simpa [payloadColumns] using hd
  let t : Fin b := ⟨j%b,Nat.mod_lt _ hb⟩
  have ht : (j/b)*b+t.val = j := by simpa [t,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j b
  have h := flatten_get (payloadColumns b p k) (j/b) hd' t
  rw [ht] at h
  have hindex : (payloadColumns b p k)[j/b] t = p[j]? := by
    simp only [payloadColumns,List.getElem_map,List.getElem_range,ht]
  rw [hindex] at h
  have hh : (p.map some ++ List.replicate (k*b-p.length) none)[j]? = some p[j]? := by
    by_cases hh : j < p.length
    · rw [List.getElem?_append_left (by simpa using hh),List.getElem?_map,
          List.getElem?_eq_getElem hh]
      rfl
    · rw [List.getElem?_append_right (by simp; omega),
          List.getElem?_eq_none (by omega : p.length ≤ j)]
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp
  rw [List.get_eq_getElem,List.get_eq_getElem]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hj,← List.getElem?_eq_getElem hq,h,hh]

theorem fullScanner_encoding_complete (r : Row (List A))
    (hr : fits List.length b r) (hf : r.size = r.tick+3) :
    acc (rowScanner b true) (encodeRow b r) := by
  have eq : encodeRow b r =
      [.start] ++ fullData (payloadColumns b r.payload (r.size-2)) ++ [.stop] := by
    unfold encodeRow fullData payloadColumns
    rw [List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro j hj
    have hl := List.mem_range.mp hj
    have ht : j < r.tick+1 := by omega
    simp [Function.comp_def,ht]
  rw [eq]
  cases hc : payloadColumns b r.payload (r.size-2) with
  | nil =>
    have hlen := congrArg List.length hc
    simp [payloadColumns] at hlen
    omega
  | cons c cs =>
    apply (fullScanner_exact _).mpr
    refine ⟨c,cs,r.payload,(r.size-2)*b-r.payload.length,rfl,?_⟩
    rw [← hc]
    exact flatten_cols _ _ _ (by simpa [Nat.mul_comm] using hr.2)

theorem fullScanner_encoding (w : List (RowSymbol A b)) :
    acc (rowScanner b true) w ↔ ∃ r : Row (List A), fits List.length b r ∧
      r.size = r.tick+3 ∧ w = encodeRow b r := by
  exact ⟨fullScanner_encoding_sound w,by
    rintro ⟨r,hr,hf,rfl⟩
    exact fullScanner_encoding_complete r hr hf⟩

#print axioms fullScanner_encoding

def boolTable : Table Bool := ⟨[false,true],by intro b; cases b <;> simp,inferInstance⟩

def isBlank : RowSymbol A b → Bool
  | .blank => true
  | _ => false

def fullPairScanner (b : Nat) : DFA (RowSymbol A b × RowSymbol A b) :=
  let d : DFA (RowSymbol A b) := rowScanner b true
  ⟨Bool × d.S,prod boolTable d.tab,(true,d.init),
    fun s a => (s.1 && isBlank a.1,d.step s.2 a.2),
    fun s => s.1 && d.out s.2⟩

theorem pair_fold (d : DFA (RowSymbol A b))
    (w : List (RowSymbol A b × RowSymbol A b)) (s : Bool × d.S) :
    w.foldl (fun s a => (s.1 && isBlank a.1,d.step s.2 a.2)) s =
      (s.1 && w.all (fun a => isBlank a.1), (w.map Prod.snd).foldl d.step s.2) := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons,ih]
    simp [Bool.and_assoc]

theorem blanks_if_all (w : List (RowSymbol A b × RowSymbol A b))
    (h : w.all (fun a => isBlank a.1) = true) :
    w.map Prod.fst = List.replicate w.length RowSymbol.blank := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ha : a.1 = .blank := by
      cases he : a.1 <;> simp_all [isBlank]
    simp [List.replicate_succ,ha,ih h.2]

theorem zip_map (w : List (RowSymbol A b × RowSymbol A b)) :
    List.zip (w.map Prod.fst) (w.map Prod.snd) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a; simp [ih]

theorem pairScanner_correct (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (fullPairScanner b) w ↔ ∃ r : Row (List A), fits List.length b r ∧
      r.size = r.tick+3 ∧ w = RawHistory.final (concrete b) r := by
  have h : acc (fullPairScanner b) w ↔
      w.all (fun a => isBlank a.1) = true ∧ acc (rowScanner b true) (w.map Prod.snd) := by
    unfold acc
    simp only [fullPairScanner,pair_fold,Bool.true_and,Bool.and_eq_true]
  rw [h]
  constructor
  · rintro ⟨hb,hf⟩
    obtain ⟨r,hr,hl,hv⟩ := (fullScanner_encoding _).mp hf
    have hlen : w.length = r.size := by
      simpa [encodeRow_length b r (by omega)] using congrArg List.length hv
    refine ⟨r,hr,hl,?_⟩
    rw [← zip_map w,blanks_if_all w hb,hv,hlen]
    rfl
  · rintro ⟨r,hr,hl,rfl⟩
    have hh : (List.replicate r.size (RowSymbol.blank : RowSymbol A b)).length =
        (encodeRow b r).length := by simp [encodeRow_length b r (by omega)]
    change (List.zip (List.replicate r.size RowSymbol.blank) (encodeRow b r)).all
      (fun a => isBlank a.1) = true ∧ acc (rowScanner b true)
        ((List.zip (List.replicate r.size RowSymbol.blank) (encodeRow b r)).map Prod.snd)
    have hh' := zip_lengths _ _ hh
    constructor
    · change _ = true
      rw [show (fun a : RowSymbol A b × RowSymbol A b => isBlank a.1) = isBlank ∘ Prod.fst from rfl, ← List.all_map,hh'.1]
      simp [isBlank]
    · rw [hh'.2]
      exact fullScanner_encoding_complete r hr hl

#print axioms pairScanner_correct

/-- Bounded cursor for the initial fixed payload. A bad character has no successor.
    After the last symbol, only padding is permitted. -/
def initSlotStep [DecidableEq A] (target : List A) :
    Option (Fin (target.length+1)) → Option A → Option (Fin (target.length+1))
  | none, _ => none
  | some i, v =>
    if hi : i.val < target.length then
      if v = some target[i.val] then some ⟨i.val+1,by omega⟩ else none
    else if v = none then some i else none

def initSlot (target : List A) : Fin (target.length+1) := ⟨0,by omega⟩
def endSlot (target : List A) : Fin (target.length+1) := ⟨target.length,by omega⟩

def tableOpt (d : Table A) : Table (Option A) :=
  let _ := d.eq
  ⟨none :: d.values.map some,by intro x; cases x <;> simp [d.all _],inferInstance⟩

def tableFin (n : Nat) : Table (Fin n) :=
  ⟨List.finRange n, (by intro x; apply List.mem_iff_getElem.mpr; exact ⟨x.val,by simp [x.isLt],by simp⟩),inferInstance⟩

inductive InitShape where
  | start | first | rest | done | reject
  deriving DecidableEq

def initShapeTable : Table InitShape :=
  ⟨[.start,.first,.rest,.done,.reject],by intro x; cases x <;> simp,inferInstance⟩

def initShapeStep : InitShape → RowSymbol A b → InitShape
  | .start, .start => .first
  | .first, .data _ true => .rest
  | .rest, .data _ false => .rest
  | .rest, .stop => .done
  | _, _ => .reject

def initialScanner [DecidableEq A] (b : Nat) (target : List A) : DFA (RowSymbol A b) :=
  ⟨InitShape × Option (Fin (target.length+1)),prod initShapeTable (tableOpt (tableFin _)),
  (.start,some (initSlot target)),fun (s,p) a =>
    (initShapeStep s a,match a with
      | .data c _ => (columns c).foldl (initSlotStep target) p
      | _ => p),
  fun (s,p) => decide (s = .done) && decide (p = some (endSlot target))⟩

theorem initSlot_dead [DecidableEq A] (target : List A) (xs : List (Option A)) :
    xs.foldl (initSlotStep target) none = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

theorem initSlot_exact [DecidableEq A] (target : List A) (xs : List (Option A))
    (q : Fin (target.length+1)) :
    xs.foldl (initSlotStep target) (some q) = some (endSlot target) ↔
    ∃ n : Nat, xs = (target.drop q.val).map some ++ List.replicate n none := by
  induction xs generalizing q with
  | nil =>
    simp only [List.foldl_nil,Option.some.injEq,List.nil_eq,List.append_eq_nil_iff,
      List.map_eq_nil_iff,List.drop_eq_nil_iff]
    constructor
    · intro h
      subst q
      exact ⟨0,by simp [endSlot]⟩
    · rintro ⟨n,h,_⟩
      apply Fin.ext
      simp only [endSlot]
      have hq := q.isLt
      omega
  | cons a xs ih =>
    by_cases hq : q.val < target.length
    · have hd : target.drop q.val = target[q.val] :: target.drop (q.val+1) :=
        List.drop_eq_getElem_cons hq
      rw [hd,List.map_cons,List.foldl_cons,initSlotStep,dif_pos hq]
      by_cases ha : a = some target[q.val]
      · subst a
        simp [ih]
      · rw [if_neg ha,initSlot_dead]
        simp [ha]
    · have hd : target.drop q.val = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hd,List.map_nil,List.foldl_cons,initSlotStep,dif_neg hq]
      cases a with
      | none =>
        rw [if_pos rfl,ih,hd,List.map_nil]
        constructor
        · rintro ⟨n,rfl⟩
          exact ⟨n+1,by simp [List.replicate_succ]⟩
        · rintro ⟨n,hn⟩
          cases n with
          | zero => simp at hn
          | succ n =>
            refine ⟨n,?_⟩
            simpa [List.replicate_succ] using hn
      | some a =>
        rw [if_neg (by simp),initSlot_dead]
        simp only [reduceCtorEq,false_iff]
        rintro ⟨n,hn⟩
        cases n <;> simp [List.replicate_succ] at hn

#print axioms initSlot_exact
def zeroData (cols : List (Fin b → Option A)) : List (RowSymbol A b) :=
  cols.map fun c => .data c false

theorem initShape_dead (w : List (RowSymbol A b)) :
    w.foldl initShapeStep InitShape.reject = InitShape.reject := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simpa [initShapeStep,List.foldl_cons] using ih

theorem initShape_done (w : List (RowSymbol A b)) :
    w.foldl initShapeStep InitShape.done = InitShape.done → w = [] := by
  cases w with
  | nil => simp
  | cons a w =>
    intro h
    have he : initShapeStep InitShape.done a = InitShape.reject := by cases a <;> rfl
    simp [List.foldl_cons,he,initShape_dead] at h

theorem initTail (w : List (RowSymbol A b)) :
    w.foldl initShapeStep InitShape.rest = InitShape.done ↔
    ∃ cols, w = zeroData cols ++ [.stop] := by
  constructor
  · intro h
    induction w with
    | nil => simp at h
    | cons a w ih =>
      cases a with
      | blank => simp [List.foldl_cons,initShapeStep,initShape_dead] at h
      | start => simp [List.foldl_cons,initShapeStep,initShape_dead] at h
      | stop =>
        have hz := initShape_done w h
        subst w
        exact ⟨[],rfl⟩
      | data c clk =>
        cases clk
        · obtain ⟨cs,rfl⟩ := ih h
          exact ⟨c::cs,rfl⟩
        · simp [List.foldl_cons,initShapeStep,initShape_dead] at h
  · rintro ⟨cs,rfl⟩
    induction cs with
    | nil => rfl
    | cons c cs ih => exact ih

theorem initShape_exact (w : List (RowSymbol A b)) :
    w.foldl initShapeStep InitShape.start = InitShape.done ↔
    ∃ c cs, w = [.start,.data c true] ++ zeroData cs ++ [.stop] := by
  constructor
  · intro h
    cases w with
    | nil => simp at h
    | cons a w =>
      cases a with
      | blank => simp [List.foldl_cons,initShapeStep,initShape_dead] at h
      | stop => simp [List.foldl_cons,initShapeStep,initShape_dead] at h
      | data => simp [List.foldl_cons,initShapeStep,initShape_dead] at h
      | start =>
        cases w with
        | nil => simp [initShapeStep] at h
        | cons a w =>
          cases a with
          | blank => simp [List.foldl_cons,initShapeStep,initShape_dead] at h
          | stop => simp [List.foldl_cons,initShapeStep,initShape_dead] at h
          | start => simp [List.foldl_cons,initShapeStep,initShape_dead] at h
          | data c t =>
            cases t
            · simp [List.foldl_cons,initShapeStep,initShape_dead] at h
            · obtain ⟨cs,rfl⟩ := (initTail w).mp h
              exact ⟨c,cs,rfl⟩
  · rintro ⟨c,cs,rfl⟩
    exact (initTail _).mpr ⟨cs,rfl⟩

def payloadOfSymbols (w : List (RowSymbol A b)) :=
  w.flatMap fun a => match a with
   | .data c _ => columns c
   | _ => []

theorem initialStages [DecidableEq A] {target : List A} (w : List (RowSymbol A b))
    (s : InitShape) (p : Option (Fin (target.length+1))) :
    w.foldl (initialScanner b target).step (s,p) =
      (w.foldl initShapeStep s, (payloadOfSymbols w).foldl (initSlotStep target) p) := by
  induction w generalizing s p with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | blank => exact ih (initShapeStep s .blank) p
    | start => exact ih (initShapeStep s .start) p
    | stop => exact ih (initShapeStep s .stop) p
    | data c t =>
      simpa only [payloadOfSymbols,List.foldl_cons,List.flatMap_cons,List.foldl_append] using
        ih (initShapeStep s (.data c t)) ((columns c).foldl (initSlotStep target) p)

theorem initialScanner_exact [DecidableEq A] (target : List A) (w : List (RowSymbol A b)) :
    acc (initialScanner b target) w ↔
      ∃ (c : Fin b → Option A) (cs : List (Fin b → Option A)) (n : Nat),
        w = [.start,.data c true] ++ zeroData cs ++ [.stop] ∧
        (c::cs).flatMap columns = target.map some ++ List.replicate n none := by
  unfold acc
  rw [show (initialScanner b target).init = (InitShape.start,some (initSlot target)) from rfl,
    initialStages]
  change (decide (_ = InitShape.done) && decide (_ = some (endSlot target))) = true ↔ _
  rw [Bool.and_eq_true]
  simp only [decide_eq_true_eq,initShape_exact,initSlot_exact,initSlot,List.drop_zero]
  have hep (c : Fin b → Option A) (cs : List (Fin b → Option A)) :
      payloadOfSymbols ([.start,.data c true] ++ zeroData cs ++ [.stop]) =
        (c::cs).flatMap columns := by
    simp [payloadOfSymbols,zeroData,List.flatMap_map,Function.comp_def]
  constructor
  · rintro ⟨⟨c,cs,rfl⟩,n,hn⟩
    exact ⟨c,cs,n,rfl,(hep c cs) ▸ hn⟩
  · rintro ⟨c,cs,n,rfl,hn⟩
    exact ⟨⟨c,cs,rfl⟩,n,by rwa [hep]⟩

#print axioms initialScanner_exact

def initData (cols : List (Fin b → Option A)) : List (RowSymbol A b) :=
  match cols with
  | [] => []
  | c::cs => .data c true :: zeroData cs

theorem zeroTick_encoding (p : List A) (n : Nat) :
    encodeRow b ⟨p,0,n+3⟩ =
      [.start] ++ initData (payloadColumns b p (n+1)) ++ [.stop] := by
  unfold encodeRow payloadColumns
  simp only [show n+3-2=n+1 by omega,List.range_succ_eq_map,List.map_cons,
    initData,zeroData,List.map_map,Function.comp_def]
  rfl

theorem initialScanner_encoding [DecidableEq A] (target : List A) (w : List (RowSymbol A b)) :
    acc (initialScanner b target) w ↔ ∃ r : Row (List A), fits List.length b r ∧
      r.payload = target ∧ r.tick = 0 ∧ w = encodeRow b r := by
  constructor
  · intro h
    obtain ⟨c,cs,n,rfl,hl⟩ := (initialScanner_exact target w).mp h
    have hh := congrArg List.length hl
    simp only [flatten_length,List.length_append,List.length_map,List.length_replicate] at hh
    refine ⟨⟨target,0,cs.length+3⟩,⟨by simp,?_⟩,rfl,rfl,?_⟩
    · have hc : target.length ≤ (c::cs).length*b := by omega
      simpa [Nat.mul_comm] using hc
    · rw [zeroTick_encoding]
      have x := encoded_columns (c::cs) target n hl
      change c::cs = payloadColumns b target (cs.length+1) at x
      rw [← x]
      rfl
  · rintro ⟨⟨p,t,m⟩,hr,rfl,rfl,rfl⟩
    have hm : m = (m-3)+3 := by have h := hr.1; change 0+3 ≤ m at h; omega
    have cap : p.length ≤ (m-3+1)*b := by
      have hp := hr.2
      change p.length ≤ b*(m-2) at hp
      rwa [Nat.mul_comm,show m-2 = m-3+1 by omega] at hp
    conv => arg 2; arg 2; rw [hm]
    rw [zeroTick_encoding]
    cases he : payloadColumns b p (m-3+1) with
    | nil =>
      have hx := congrArg List.length he
      simp [payloadColumns] at hx
    | cons c cs =>
      apply (initialScanner_exact p _).mpr
      refine ⟨c,cs,(m-3+1)*b-p.length,rfl,?_⟩
      rw [← he]
      exact flatten_cols _ _ _ cap

#print axioms initialScanner_encoding

def preMap (d : DFA A) (f : B → A) : DFA B :=
  ⟨d.S,d.tab,d.init,fun s x => d.step s (f x),d.out⟩

theorem preMap_ok (d : DFA A) (f : B → A) (w : List B) :
    acc (preMap d f) w ↔ acc d (w.map f) := by
  unfold acc preMap
  have hh : ∀ q : d.S,
      w.foldl (fun z a => d.step z (f a)) q = (w.map f).foldl d.step q := by
    induction w with
    | nil => intro q; rfl
    | cons a w ih => intro q; exact ih _
  simp only [hh]

def blankUpper (b : Nat) (d : DFA (RowSymbol A b)) : DFA (RowSymbol A b × RowSymbol A b) :=
  ⟨Bool × d.S,prod boolTable d.tab,(true,d.init),
    fun s a => (s.1 && isBlank a.1,d.step s.2 a.2),
    fun s => s.1 && d.out s.2⟩

theorem blankUpper_ok (b : Nat) (d : DFA (RowSymbol A b)) (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (blankUpper b d) w ↔
      w.all (fun a => isBlank a.1) = true ∧ acc d (w.map Prod.snd) := by
  unfold acc
  simp only [blankUpper,pair_fold,Bool.true_and,Bool.and_eq_true]

def initPairScanner [DecidableEq A] (b : Nat) (target : List A) : DFA (RowSymbol A b × RowSymbol A b) :=
  preMap (blankUpper b (initialScanner b target)) Prod.swap

theorem swap_tracks (w : List (RowSymbol A b × RowSymbol A b)) :
    (w.map Prod.swap).map Prod.fst = w.map Prod.snd := by
  simp [List.map_map,Function.comp_def]

theorem initialPairScanner_correct [DecidableEq A] (target : List A)
    (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (initPairScanner b target) w ↔ ∃ r : Row (List A), fits List.length b r ∧
      r.payload = target ∧ r.tick = 0 ∧ w = RawHistory.initial (concrete b) r := by
  rw [initPairScanner,preMap_ok,blankUpper_ok]
  have hs : (w.map Prod.swap).map Prod.snd = w.map Prod.fst := by simp [List.map_map,Function.comp_def]
  rw [hs,initialScanner_encoding]
  constructor
  · rintro ⟨hb,r,hr,hp,ht,hv⟩
    have hlen : w.length = r.size := by
      have ha := hr.1
      simpa [encodeRow_length b r (by omega)] using congrArg List.length hv
    have hb' := blanks_if_all (w.map Prod.swap) hb
    simp only [swap_tracks,List.length_map] at hb'
    refine ⟨r,hr,hp,ht,?_⟩
    rw [← zip_map w,hb',hv,hlen]
    rfl
  · rintro ⟨r,hr,hp,ht,rfl⟩
    have ha := hr.1
    have hl : (encodeRow b r).length =
        (List.replicate r.size (RowSymbol.blank : RowSymbol A b)).length := by
      simp [encodeRow_length b r (by omega)]
    have he := zip_lengths _ _ hl
    change (List.map Prod.swap ((encodeRow b r).zip (List.replicate r.size RowSymbol.blank))).all
      (fun a => isBlank a.1) = true ∧ ∃ r' : Row (List A), fits List.length b r' ∧
      r'.payload = target ∧ r'.tick = 0 ∧
      (((encodeRow b r).zip (List.replicate r.size RowSymbol.blank)).map Prod.fst) = encodeRow b r'
    refine ⟨?_,r,hr,hp,ht,he.1⟩
    rw [show (fun a : RowSymbol A b × RowSymbol A b => isBlank a.1) =
        isBlank ∘ Prod.fst from rfl, ← List.all_map,swap_tracks,he.2]
    simp [isBlank]

#print axioms initialPairScanner_correct
end RawScanners
