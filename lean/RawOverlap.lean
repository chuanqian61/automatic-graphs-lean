import RawScanners
namespace RawOverlap
open History Machines RawHistory RawScanners
variable {A : Type}

theorem zeroTail (w : List (RowSymbol A b)) :
    w.foldl (shapeStep false) Shape.zeros = Shape.done ↔
    ∃ cs, w = zeroData cs ++ [.stop] := by
  constructor
  · intro h
    induction w with
    | nil => simp at h
    | cons a w ih =>
      cases a with
      | blank => simp [List.foldl_cons,shapeStep,shape_dead] at h
      | start => simp [List.foldl_cons,shapeStep,shape_dead] at h
      | stop =>
        have hz := shape_done false w h
        subst w
        exact ⟨[],rfl⟩
      | data c clk =>
        cases clk
        · obtain ⟨cs,rfl⟩ := ih h
          exact ⟨c::cs,rfl⟩
        · simp [List.foldl_cons,shapeStep,shape_dead] at h
  · rintro ⟨cs,rfl⟩
    induction cs with
    | nil => rfl
    | cons c cs ih => exact ih

theorem onesTail_sound (w : List (RowSymbol A b))
    (h : w.foldl (shapeStep false) Shape.ones = Shape.done) :
    ∃ cs ds, w = fullData cs ++ zeroData ds ++ [.stop] := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases a with
    | blank => simp [List.foldl_cons,shapeStep,shape_dead] at h
    | start => simp [List.foldl_cons,shapeStep,shape_dead] at h
    | stop =>
      have hz := shape_done false w h
      subst w
      exact ⟨[],[],rfl⟩
    | data c clk =>
      cases clk
      · obtain ⟨ds,rfl⟩ := (zeroTail w).mp h
        exact ⟨[],c::ds,rfl⟩
      · obtain ⟨cs,ds,rfl⟩ := ih h
        exact ⟨c::cs,ds,rfl⟩

theorem onesTail_complete (cs ds : List (Fin b → Option A)) :
    (fullData cs ++ zeroData ds ++ [RowSymbol.stop]).foldl (shapeStep false) Shape.ones = Shape.done := by
  induction cs with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      exact (zeroTail _).mpr ⟨ds,rfl⟩
  | cons c cs ih => exact ih

theorem shape_exact (w : List (RowSymbol A b)) :
    w.foldl (shapeStep false) Shape.start = Shape.done ↔
    ∃ c cs ds, w = [.start,.data c true] ++ fullData cs ++ zeroData ds ++ [.stop] := by
  constructor
  · intro h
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
            · obtain ⟨cs,ds,rfl⟩ := onesTail_sound w h
              exact ⟨c,cs,ds,rfl⟩
  · rintro ⟨c,cs,ds,rfl⟩
    exact onesTail_complete cs ds

theorem ordinaryScanner_exact (w : List (RowSymbol A b)) :
    acc (rowScanner b false) w ↔
      ∃ (c : Fin b → Option A) (cs ds : List (Fin b → Option A)) (p : List A) (n : Nat),
        w = [.start,.data c true] ++ fullData cs ++ zeroData ds ++ [.stop] ∧
        ((c::cs)++ds).flatMap columns = p.map some ++ List.replicate n none := by
  unfold acc
  rw [show (rowScanner b false).init = (Shape.start,some false) from rfl,rowScanner_stages]
  change (decide (_ = Shape.done) && (_ : Option Bool).isSome) = true ↔ _
  rw [Bool.and_eq_true]
  simp only [decide_eq_true_eq,shape_exact,← Option.isSome_iff_ne_none]
  have hp (xs : List (Fin b → Option A)) :
      payloadOfSymbols (fullData xs) = xs.flatMap columns ∧
      payloadOfSymbols (zeroData xs) = xs.flatMap columns := by
    simp [payloadOfSymbols,fullData,zeroData,List.flatMap_map,Function.comp_def]
  have hx (c : Fin b → Option A) (cs ds : List (Fin b → Option A)) :
      payloadOfSymbols ([.start,.data c true] ++ fullData cs ++ zeroData ds ++ [.stop]) =
        ((c::cs)++ds).flatMap columns := by
    unfold payloadOfSymbols
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_nil]
    change columns c ++ payloadOfSymbols (fullData cs) ++ payloadOfSymbols (zeroData ds) = _
    rw [(hp cs).1,
      (hp ds).2]
  constructor
  · rintro ⟨⟨c,cs,ds,rfl⟩,h⟩
    change ((payloadOfSymbols _).foldl payloadStep (some false)).isSome = true at h
    rw [hx,Option.isSome_iff_ne_none] at h
    obtain ⟨p,n,he⟩ := payload_sound _ h
    exact ⟨c,cs,ds,p,n,rfl,he⟩
  · rintro ⟨c,cs,ds,p,n,rfl,h⟩
    refine ⟨⟨c,cs,ds,rfl⟩,?_⟩
    change ((payloadOfSymbols _).foldl payloadStep (some false)).isSome = true
    rw [hx,h,payload_complete]
    rfl

#print axioms ordinaryScanner_exact

theorem clock_encoding (p : List A) (n m : Nat) :
    encodeRow b ⟨p,n,n+1+m+2⟩ =
      [.start] ++ fullData (payloadColumns b p (n+1)) ++
      zeroData (((List.range m).map (fun j => n+1+j)).map
        (fun j k => p[j*b+k.val]?)) ++ [.stop] := by
  unfold encodeRow fullData zeroData payloadColumns
  simp only [Nat.add_sub_cancel,List.range_add (n := n+1) (m := m),List.map_append,List.map_map,
    Function.comp_def,List.append_assoc]
  have h₁ :
      (List.range (n+1)).map (fun j =>
        RowSymbol.data (fun k : Fin b => p[j*b+k.val]?) (decide (j<n+1))) =
      (List.range (n+1)).map (fun j => RowSymbol.data (fun k : Fin b => p[j*b+k.val]?) true) := by
    apply List.map_congr_left
    intro j hj
    simp [List.mem_range.mp hj]
  have h₂ :
      (List.range m).map (fun j =>
        RowSymbol.data (fun k : Fin b => p[(n+1+j)*b+k.val]?) (decide (n+1+j<n+1))) =
      (List.range m).map (fun j => RowSymbol.data (fun k : Fin b => p[(n+1+j)*b+k.val]?) false) := by
    apply List.map_congr_left
    intro j _
    have hj : ¬ n+1+j<n+1 := by omega
    simp [hj]
  rw [h₁,h₂]

theorem ordinaryScanner_encoding (w : List (RowSymbol A b)) :
    acc (rowScanner b false) w ↔
      ∃ r : Row (List A), fits List.length b r ∧ w = encodeRow b r := by
  constructor
  · intro h
    obtain ⟨c,cs,ds,p,np,rfl,hl⟩ := (ordinaryScanner_exact w).mp h
    have hh := congrArg List.length hl
    simp only [flatten_length,List.length_cons,List.length_append,List.length_map,List.length_replicate] at hh
    let r : Row (List A) := ⟨p,cs.length,cs.length+1+ds.length+2⟩
    refine ⟨r,⟨by dsimp [r]; omega,?_⟩,?_⟩
    · dsimp [r]
      rw [Nat.add_sub_cancel,Nat.mul_comm]
      exact (show p.length ≤ (cs.length+1+ds.length)*b by omega)
    · have z := encoded_columns ((c::cs)++ds) p np hl
      simp only [List.length_append,List.length_cons,List.range_add (n := cs.length+1) (m := ds.length),
        List.map_append] at z
      have e₁ : c::cs = payloadColumns b p (cs.length+1) := by
        have ht := congrArg (List.take (cs.length+1)) z
        rw [List.take_left' (by simp),List.take_left' (by simp)] at ht
        exact ht
      have e₂ : ds = (((List.range ds.length).map (fun j => cs.length+1+j)).map
          (fun j k => p[j*b+k.val]?)) := by
        have ht := congrArg (List.drop (cs.length+1)) z
        rw [List.drop_left' (by simp),List.drop_left' (by simp)] at ht
        exact ht
      rw [show encodeRow b r = _ from clock_encoding p cs.length ds.length,← e₁,← e₂]
      rfl
  · rintro ⟨⟨p,n,k⟩,hr,rfl⟩
    have hb := hr.1
    change n+3 ≤ k at hb
    let m := k-n-3
    have hm : k = n+1+m+2 := by dsimp [m]; omega
    change acc (rowScanner b false) (encodeRow b ⟨p,n,k⟩)
    rw [hm,clock_encoding]
    cases he : payloadColumns b p (n+1) with
    | nil =>
      have hlen := congrArg List.length he
      simp [payloadColumns] at hlen
    | cons c cs =>
      let ds := (((List.range m).map (fun j => n+1+j)).map (fun j (k : Fin b) => p[j*b+k.val]?))
      apply (ordinaryScanner_exact _).mpr
      refine ⟨c,cs,ds,p,(n+1+m)*b-p.length,rfl,?_⟩
      have eq : (c::cs)++ds = payloadColumns b p (n+1+m) := by
        rw [← he]
        simp [ds,payloadColumns,List.range_add (n := n+1) (m := m)]
      rw [eq]
      exact flatten_cols _ _ _ (by
        have hcap := hr.2
        change p.length ≤ b*(k-2) at hcap
        rwa [hm,Nat.add_sub_cancel,Nat.mul_comm] at hcap)

#print axioms ordinaryScanner_encoding

inductive ClockState where
  | before | after | reject
  deriving DecidableEq

def clockTable : Table ClockState :=
  ⟨[.before,.after,.reject],by intro c; cases c <;> simp,inferInstance⟩

/-- Pair orientation is (new,old). The sole unequal bit must be (true,false).
    Since each component is separately a unary clock, this is exactly +1. -/
def clockStep : ClockState → Bool × Bool → ClockState
  | .before, (true,true) => .before
  | .before, (true,false) => .after
  | .after, (false,false) => .after
  | _, _ => .reject

def tickPairs (w : List (RowSymbol A b × RowSymbol A b)) : List (Bool × Bool) :=
  w.flatMap fun a => match a with
  | (.data _ u,.data _ v) => [(u,v)]
  | _ => []

def tickDFA (b : Nat) : DFA (RowSymbol A b × RowSymbol A b) :=
  ⟨_,clockTable,.before,(fun q a =>
    match a with
    | (.data _ u,.data _ v) => clockStep q (u,v)
    | _ => q),fun q => decide (q = .after)⟩

theorem tickRun (w : List (RowSymbol A b × RowSymbol A b)) (q : ClockState) :
    w.foldl (tickDFA b).step q = (tickPairs w).foldl clockStep q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨x,y⟩ := a
    cases x <;> cases y <;>
      simp only [List.foldl_cons,List.flatMap_cons,List.foldl_append,tickPairs] <;>
      first | exact ih _ | rfl

theorem clockReject (w : List (Bool × Bool)) :
    w.foldl clockStep ClockState.reject = .reject := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem clockAfter (w : List (Bool × Bool)) :
    w.foldl clockStep ClockState.after = .after ↔ w = List.replicate w.length (false,false) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨x,y⟩ := a
    cases x <;> cases y <;> simp [clockStep,clockReject,ih,List.replicate_succ]

theorem clockBefore (w : List (Bool × Bool)) :
    w.foldl clockStep ClockState.before = .after ↔
      ∃ i j, w = List.replicate i (true,true) ++ [(true,false)] ++ List.replicate j (false,false) := by
  constructor
  · intro h
    induction w with
    | nil => simp at h
    | cons a w ih =>
      obtain ⟨x,y⟩ := a
      cases x <;> cases y
      · simp [clockStep,clockReject] at h
      · simp [clockStep,clockReject] at h
      · exact ⟨0,w.length,by simpa using congrArg (List.cons (true,false)) ((clockAfter w).mp h)⟩
      · obtain ⟨i,j,rfl⟩ := ih h
        exact ⟨i+1,j,by simp [List.replicate_succ]⟩
  · rintro ⟨i,j,rfl⟩
    induction i with
    | zero =>
      exact (clockAfter _).mpr (by simp)
    | succ i ih =>
      simpa only [List.replicate_succ,List.cons_append,List.foldl_cons,clockStep] using ih

theorem tickDFA_ok (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (tickDFA b) w ↔
    ∃ i j, tickPairs w = List.replicate i (true,true) ++ [(true,false)] ++ List.replicate j (false,false) := by
  unfold acc
  let _ : DecidableEq (tickDFA b : DFA (RowSymbol A b × RowSymbol A b)).S := clockTable.eq
  change decide (w.foldl (tickDFA b).step ClockState.before = ClockState.after) = true ↔ _
  rw [decide_eq_true_eq,tickRun,clockBefore]

def unpackPair (a : RowSymbol A b × RowSymbol A b) : List (Option A × Option A) :=
  match a with
  | (.data x _,.data y _) =>
    (List.finRange b).filterMap fun i =>
      match y i, x i with
      | none, none => none
      | u,v => some (u,v)
  | _ => []

def payloadConvolution (w : List (RowSymbol A b × RowSymbol A b)) := w.flatMap unpackPair

def sourcePass (b : Nat) (d : DFA (Option A × Option A)) : DFA (RowSymbol A b × RowSymbol A b) :=
  ⟨d.S,d.tab,d.init,fun q a => (unpackPair a).foldl d.step q,d.out⟩

theorem unpack_fold (d : DFA (Option A × Option A))
    (w : List (RowSymbol A b × RowSymbol A b)) (q : d.S) :
    w.foldl (sourcePass b d).step q = (payloadConvolution w).foldl d.step q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [payloadConvolution,List.flatMap_cons,List.foldl_cons,List.foldl_append,sourcePass]
    exact ih _

theorem sourcePass_ok (d : DFA (Option A × Option A)) (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (sourcePass b d) w ↔ acc d (payloadConvolution w) := by
  unfold acc
  change d.out (w.foldl (sourcePass b d).step d.init) = true ↔ _
  rw [unpack_fold]

def overlapScanner (b : Nat) (d : DFA (Option A × Option A)) : DFA (RowSymbol A b × RowSymbol A b) :=
  conj (preMap (rowScanner b false) Prod.fst)
    (conj (preMap (rowScanner b false) Prod.snd) (conj (tickDFA b) (sourcePass b d)))

theorem overlapScanner_components (d : DFA (Option A × Option A))
    (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (overlapScanner b d) w ↔
      (∃ x : Row (List A), fits List.length b x ∧ w.map Prod.fst = encodeRow b x) ∧
      (∃ y : Row (List A), fits List.length b y ∧ w.map Prod.snd = encodeRow b y) ∧
      (∃ i j, tickPairs w = List.replicate i (true,true) ++ [(true,false)] ++
        List.replicate j (false,false)) ∧ acc d (payloadConvolution w) := by
  simp only [overlapScanner,both,preMap_ok,ordinaryScanner_encoding,tickDFA_ok,sourcePass_ok]

#print axioms overlapScanner_components
theorem zip_maps {X Y Z : Type} (l : List X) (f : X → Y) (g : X → Z) :
    List.zip (l.map f) (l.map g) = l.map (fun a => (f a,g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

def dataPair (b : Nat) (x y : Row (List A)) (j : Nat) :
    RowSymbol A b × RowSymbol A b :=
  (.data (fun k => x.payload[j*b+k.val]?) (decide (j < x.tick+1)),
   .data (fun k => y.payload[j*b+k.val]?) (decide (j < y.tick+1)))

theorem zip_rows (x y : Row (List A)) (hs : x.size = y.size) :
    List.zip (encodeRow b x) (encodeRow b y) =
      [(.start,.start)] ++ (List.range (x.size-2)).map (dataPair b x y) ++ [(.stop,.stop)] := by
  unfold encodeRow
  simp only [List.append_assoc,List.singleton_append,List.cons_append]
  rw [← hs,List.zip_cons_cons]
  congr 1
  simp only [List.nil_append]
  rw [zipJoin _ _ _ _ (by simp),zip_maps]
  rfl

theorem ticks_on_rows (x y : Row (List A)) (hs : x.size = y.size) :
    tickPairs (List.zip (encodeRow b x) (encodeRow b y)) =
      (List.range (x.size-2)).map
        (fun j => (decide (j < x.tick+1),decide (j < y.tick+1))) := by
  rw [zip_rows x y hs]
  simp [tickPairs,List.flatMap_map,Function.comp_def,dataPair]
  rw [← List.flatMap_singleton' ((List.range (x.size-2)).map
    (fun j => (decide (j < x.tick+1),decide (j < y.tick+1))))]
  simp [List.flatMap_map,Function.comp_def]

theorem range_const {B : Type} (f : Nat → B) (n : Nat) (v : B)
    (h : ∀ j<n, f j = v) : (List.range n).map f = List.replicate n v := by
  rw [show List.replicate n v = (List.range n).map (fun _ => v) by simp [List.map_const']]
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem unary_width (n k : Nat) (h : n ≤ k) :
    (List.range k).map (fun j => decide (j<n)) =
    List.replicate n true ++ List.replicate (k-n) false := by
  rw [show k = n+(k-n) by omega,List.range_add (n := n) (m := k-n),
    List.map_append,List.map_map]
  congr 1
  · exact range_const _ _ _ (fun j h => by simp [h])
  · rw [show n+(k-n)-n=k-n by omega]
    apply range_const
    intro j _
    have hj : ¬ n+j<n := by omega
    simp [Function.comp_def,hj]

theorem tickOnEncoding (x y : Row (List A)) (hs : x.size=y.size)
    (hx : fits List.length b x) (hy : fits List.length b y) :
    acc (tickDFA b) (List.zip (encodeRow b x) (encodeRow b y)) ↔ x.tick=y.tick+1 := by
  rw [tickDFA_ok,ticks_on_rows x y hs]
  have hxt := hx.1
  have hyt := hy.1
  constructor
  · rintro ⟨i,j,h⟩
    have h₁ := congrArg (fun l : List (Bool × Bool) => (l.map Prod.fst).count true) h
    have h₂ := congrArg (fun l : List (Bool × Bool) => (l.map Prod.snd).count true) h
    simp only [List.map_map,Function.comp_def] at h₁ h₂
    rw [unary_width _ _ (by omega)] at h₁ h₂
    simp [List.count_replicate] at h₁ h₂
    omega
  · intro ht
    have hbig : y.tick+1+1 ≤ x.size-2 := by omega
    let k := x.size-2-(y.tick+1+1)
    have he : x.size-2 = (y.tick+1+1)+k := by dsimp [k]; omega
    refine ⟨y.tick+1,k,?_⟩
    rw [he,List.range_add (n := y.tick+1+1) (m := k),List.map_append,List.map_map,
      List.range_succ]
    simp only [List.map_append,List.map_singleton,Function.comp_def]
    have h₁ : (List.range (y.tick+1)).map
        (fun j => (decide (j < x.tick+1),decide (j < y.tick+1))) =
          List.replicate (y.tick+1) (true,true) := by
      apply range_const
      intro j hl
      simp [hl,show j < x.tick+1 by omega]
    have h₂ : (List.range k).map
        (fun j => (decide (y.tick+1+1+j < x.tick+1),decide (y.tick+1+1+j < y.tick+1))) =
          List.replicate k (false,false) := by
      apply range_const
      intro j _
      simp [show ¬ y.tick+1+1+j < x.tick+1 by omega,show ¬ y.tick+1+1+j < y.tick+1 by omega]
    rw [h₁,h₂]
    simp [ht]

#print axioms tickOnEncoding

def logicalConv (x y : List A) : List (Option A × Option A) :=
  (List.range (max x.length y.length)).map (fun j => (x[j]?,y[j]?))

def packedAt (x y : List A) (j : Nat) : List (Option A × Option A) :=
  match x[j]?, y[j]? with
  | none, none => []
  | u,v => [(u,v)]

theorem finRange_vals (b : Nat) :
    (List.finRange b).map Fin.val = List.range b := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem flat_product {X : Type} (n b : Nat) (f : Nat → List X) :
    (List.range n).flatMap (fun j => (List.range b).flatMap (fun k => f (j*b+k))) =
      (List.range (n*b)).flatMap f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul,
      List.range_add (n := n*b) (m := b),List.flatMap_append,List.flatMap_map]

theorem flat_congr {X Y : Type} {l : List X} {f g : X → List Y}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih fun x hx => h x (by simp [hx])]

theorem unpack_on_rows (x y : Row (List A)) (hs : x.size=y.size) :
    payloadConvolution (List.zip (encodeRow b x) (encodeRow b y)) =
      (List.range ((x.size-2)*b)).flatMap (packedAt y.payload x.payload) := by
  rw [zip_rows x y hs]
  simp only [payloadConvolution,List.flatMap_append,List.flatMap_singleton,unpackPair,
    List.nil_append,List.append_nil,List.flatMap_map]
  rw [← flat_product]
  apply flat_congr
  intro j _
  unfold dataPair
  rw [← finRange_vals b,List.flatMap_map]
  have hl : ∀ xs : List (Fin b),
      xs.filterMap (fun i => match y.payload[j*b+i.val]?, x.payload[j*b+i.val]? with
        | none, none => none
        | u,v => some (u,v)) =
      xs.flatMap (fun i => packedAt y.payload x.payload (j*b+i.val)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons]
      simp only [List.filterMap_cons]
      simp only [packedAt] at ih
      unfold packedAt
      cases hy : y.payload[j*b+i.val]? <;> cases hx : x.payload[j*b+i.val]? <;>
        simp [hy,hx,ih]
  exact hl _

theorem packed_eq_logical (x y : List A) (n : Nat) (h : max x.length y.length ≤ n) :
    (List.range n).flatMap (packedAt x y) = logicalConv x y := by
  let m := max x.length y.length
  rw [show n = m+(n-m) by omega,List.range_add (n := m) (m := n-m),
    List.flatMap_append,List.flatMap_map]
  have tail : (List.range (n-m)).flatMap (fun a => packedAt x y (m+a)) = [] := by
    rw [show (List.range (n-m)).flatMap (fun a => packedAt x y (m+a)) =
        (List.range (n-m)).flatMap (fun _ => []) from by
          apply flat_congr
          intro j _
          unfold packedAt
          rw [List.getElem?_eq_none (by dsimp [m]; omega : x.length ≤ m+j),
            List.getElem?_eq_none (by dsimp [m]; omega : y.length ≤ m+j)]]
    simp
  rw [tail,List.append_nil]
  unfold logicalConv
  rw [← List.flatMap_singleton' ((List.range m).map (fun j => (x[j]?,y[j]?))),List.flatMap_map]
  apply flat_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  unfold packedAt
  by_cases hx : j < x.length
  · rw [List.getElem?_eq_getElem hx]
  · have hy : j < y.length := by dsimp [m] at hj'; omega
    rw [List.getElem?_eq_getElem hy]
    cases x[j]? <;> rfl

theorem unpack_correct (x y : Row (List A)) (hs : x.size=y.size)
    (hx : fits List.length b x) (hy : fits List.length b y) :
    payloadConvolution (List.zip (encodeRow b x) (encodeRow b y)) =
      logicalConv y.payload x.payload := by
  rw [unpack_on_rows x y hs,packed_eq_logical]
  have h₁ := hx.2
  have h₂ := hy.2
  rw [← hs] at h₂
  rw [Nat.mul_comm]
  omega

theorem overlapScanner_exact (d : DFA (Option A × Option A))
    (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (overlapScanner b d) w ↔
      ∃ x y : Row (List A), fits List.length b x ∧ fits List.length b y ∧
        x.size=y.size ∧ x.tick=y.tick+1 ∧
        acc d (logicalConv y.payload x.payload) ∧ w = middle (concrete b) x y := by
  have hh : acc (overlapScanner b d) w ↔
      (∃ x : Row (List A), fits List.length b x ∧ w.map Prod.fst = encodeRow b x) ∧
      (∃ y : Row (List A), fits List.length b y ∧ w.map Prod.snd = encodeRow b y) ∧
      acc (tickDFA b) w ∧ acc d (payloadConvolution w) := by
    simp only [overlapScanner,both,preMap_ok,ordinaryScanner_encoding,sourcePass_ok]
  rw [hh]
  constructor
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩,hclock,hpayload⟩
    have hw : w = List.zip (encodeRow b x) (encodeRow b y) := by
      rw [← ex,← ey,zip_map]
    have hlx := congrArg List.length ex
    have hly := congrArg List.length ey
    have hxt := hx.1
    have hyt := hy.1
    simp only [List.length_map,encodeRow_length b x (by omega),encodeRow_length b y (by omega)] at hlx hly
    have hs : x.size=y.size := by omega
    rw [hw,tickOnEncoding x y hs hx hy] at hclock
    rw [hw,unpack_correct x y hs hx hy] at hpayload
    exact ⟨x,y,hx,hy,hs,hclock,hpayload,hw⟩
  · rintro ⟨x,y,hx,hy,hs,hc,hp,rfl⟩
    change (∃ x', _ ∧ ((encodeRow b x).zip (encodeRow b y)).map Prod.fst = encodeRow b x') ∧
      (∃ y', _ ∧ ((encodeRow b x).zip (encodeRow b y)).map Prod.snd = encodeRow b y') ∧
      acc (tickDFA b) ((encodeRow b x).zip (encodeRow b y)) ∧
      acc d (payloadConvolution ((encodeRow b x).zip (encodeRow b y)))
    have hxt := hx.1
    have hyt := hy.1
    have hl : (encodeRow b x).length = (encodeRow b y).length := by
      rw [encodeRow_length b x (by omega),encodeRow_length b y (by omega),hs]
    obtain ⟨ex,ey⟩ := zip_lengths _ _ hl
    exact ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩,(tickOnEncoding x y hs hx hy).mpr hc,
      (unpack_correct x y hs hx hy).symm ▸ hp⟩

#print axioms overlapScanner_exact
end RawOverlap
