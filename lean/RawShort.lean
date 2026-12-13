import RawPositive
namespace RawShort
open History Machines RawHistory RawScanners RawOverlap RawAssembly RawParsing RawPositive
variable {A : Type}

def modulus (n : Nat) := 2*(n+2)

def modVal (n k : Nat) : Fin (modulus n) := ⟨k % modulus n, Nat.mod_lt _ (by unfold modulus; omega)⟩

def capVal (n k : Nat) : Fin (n+2) := ⟨min k (n+1),by have h := Nat.min_le_right k (n+1); omega⟩

def State (n : Nat) := Fin (n+2) × Fin (modulus n) × Fin (n+2) × Fin (modulus n)

def stateTable (n : Nat) : Table (State n) :=
  prod (tableFin _) (prod (tableFin _) (prod (tableFin _) (tableFin _)))

def state (n idx accum ticks seg : Nat) : State n :=
  (capVal n idx,modVal n accum,capVal n ticks,modVal n seg)

def shortStep (n : Nat) (z : State n) (a : RowSymbol A b) : State n :=
  let (idx,accu,ticks,seg) := z
  match a with
  | .blank => (idx, modVal n (accu.val + if idx.val = 0 then 1 else 0),ticks,seg)
  | .start => (idx,accu,capVal n 0,modVal n 1)
  | .data _ clk => (idx,accu,capVal n (ticks.val + if clk then 1 else 0),modVal n (seg.val+1))
  | .stop => (capVal n (idx.val+1),
      modVal n (accu.val + if ticks.val = idx.val + 1 then seg.val+1 else n+2),
      capVal n 0,modVal n 0)

def shortColor (b n : Nat) : DFA (RowSymbol A b) :=
  ⟨_,stateTable n,state n 0 0 0 0,shortStep n,fun z =>
    decide (z.1.val=n ∧ z.2.1.val ≥ n+2)⟩

theorem modVal_add (n x y : Nat) :
    modVal n ((modVal n x).val+y) = modVal n (x+y) := by
  apply Fin.ext
  simp only [modVal]
  exact (Nat.mod_add_mod x (modulus n) y)

theorem capVal_add (n x y : Nat) :
    capVal n ((capVal n x).val+y) = capVal n (x+y) := by
  apply Fin.ext
  simp only [capVal]
  by_cases h : x ≤ n+1
  · simp [Nat.min_eq_left h]
  · have e : n+1 ≤ x := by omega
    rw [Nat.min_eq_right e,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]

theorem data_fold (cs : List ((Fin b → Option A) × Bool)) (n idx accum t len : Nat) :
    (dataSymbols cs).foldl (shortStep n) (state n idx accum t len) =
      state n idx accum (t+(cs.map Prod.snd).count true) (len+cs.length) := by
  induction cs generalizing t len with
  | nil => simp [dataSymbols]
  | cons h cs ih =>
    obtain ⟨c,clk⟩ := h
    have hh : shortStep n (state n idx accum t len) (RowSymbol.data c clk) =
        state n idx accum (t+if clk then 1 else 0) (len+1) := by
      simp [shortStep,state,modVal_add,capVal_add]
    simp only [dataSymbols,List.map_cons,List.foldl_cons,hh]
    change (dataSymbols cs).foldl (shortStep n)
      (state n idx accum (t+if clk then 1 else 0) (len+1)) = _
    rw [ih]
    have ht : t+(if clk then 1 else 0)+(cs.map Prod.snd).count true =
      t+(((c,clk)::cs).map Prod.snd).count true := by cases clk <;> simp <;> omega
    have hl : len+1+cs.length = len+((c,clk)::cs).length := by simp; omega
    rw [ht,hl]
    rfl

theorem row_fold (r : Row (List A)) (hr : fits List.length b r) (n idx a : Nat)
    (hi : idx<n) :
    (encodeRow b r).foldl (shortStep n) (state n idx a 0 0) =
      state n (idx+1) (a+weight (n+2) idx r) 0 0 := by
  let cs := (List.range (r.size-2)).map (fun j =>
    ((fun k : Fin b => r.payload[j*b+k.val]?),decide (j<r.tick+1)))
  have rs := hr.1
  have hs : encodeRow b r = [.start] ++ dataSymbols cs ++ [.stop] := by
    simp [encodeRow,cs,dataSymbols,List.map_map,Function.comp_def]
  have hcount : (cs.map Prod.snd).count true = r.tick+1 := by
    simp only [cs,List.map_map,Function.comp_def]
    rw [unary_width _ _ (by omega)]
    simp [List.count_replicate]
  have hlen : cs.length = r.size-2 := by simp [cs]
  rw [hs]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  change shortStep n ((dataSymbols cs).foldl (shortStep n) (state n idx a 0 1))
    RowSymbol.stop = _
  rw [data_fold,hcount,hlen]
  have hidx : (capVal n idx).val = idx := by simp [capVal,Nat.min_eq_left (by omega : idx≤n+1)]
  have htick : (capVal n (r.tick+1)).val = idx+1 ↔ r.tick=idx := by
    simp only [capVal]
    by_cases ht : r.tick+1 ≤ n+1
    · simp [Nat.min_eq_left ht]
    · rw [Nat.min_eq_right (by omega)]
      constructor <;> intro e <;> omega
  have hrow : 1 + (r.size-2) + 1 = r.size := by omega
  have hz : modVal n ((modVal n a).val + (modVal n (1+(r.size-2))).val+1) =
      modVal n (a+r.size) := by
    rw [Nat.add_assoc,modVal_add]
    apply Fin.ext
    simp only [modVal]
    rw [show a + ((1+(r.size-2)) % modulus n + 1) =
      a+1+(1+(r.size-2)) % modulus n by omega, Nat.add_mod_mod]
    rw [Nat.add_assoc a,show 1+(1+(r.size-2))=r.size by omega]
  simp only [Nat.zero_add,shortStep,state,hidx]
  by_cases ht : r.tick=idx
  · have hp := htick.mpr ht
    rw [if_pos hp,← Nat.add_assoc,hz]
    simp [weight,ht]
  · simp [weight,ht,mt htick.mp ht,modVal_add]

#print axioms row_fold

theorem blank_fold (n idx a k : Nat) :
    (List.replicate k (RowSymbol.blank : RowSymbol A b)).foldl (shortStep n) (state n idx a 0 0) =
      state n idx (a + if (capVal n idx).val = 0 then k else 0) 0 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.foldl_cons]
    have he : shortStep n (state n idx a 0 0) (RowSymbol.blank : RowSymbol A b) =
        state n idx (a + if (capVal n idx).val = 0 then 1 else 0) 0 0 := by
      simp [shortStep,state,modVal_add]
    rw [he,ih]
    by_cases h : (capVal n idx).val = 0
    · simp only [if_pos h]
      rw [show a+1+k=a+(k+1) by omega]
    · simp [h]

theorem rows_fold (rs : List (Row (List A))) (n idx a : Nat)
    (hn : idx+rs.length≤n) (hr : ∀ r ∈ rs, fits List.length b r) :
    (encodeRows b rs).foldl (shortStep n) (state n idx a 0 0) =
      state n (idx+rs.length) (a+total (n+2) idx rs) 0 0 := by
  induction rs generalizing idx a with
  | nil => simp [encodeRows,total]
  | cons r rs ih =>
    have hr' := hr r (by simp)
    have hn' : idx+1+rs.length ≤ n := by simp at hn; omega
    have hi : idx<n := by omega
    simp only [encodeRows,List.flatMap_cons,List.foldl_append]
    rw [row_fold r hr' n idx a hi]
    change (encodeRows b rs).foldl (shortStep n) (state n (idx+1)
      (a + weight (n+2) idx r) 0 0) = _
    rw [ih _ _ hn' (fun r hm => hr r (by simp [hm]))]
    simp [total,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]


theorem quotient_mod (a d : Nat) (hd : 0 < d) :
    a % (2*d) ≥ d ↔ (a/d)%2=1 := by
  rw [← Nat.mod_mul_left_div_self a d 2]
  have h := Nat.mod_lt a (by omega : 0 < 2*d)
  have hu := (Nat.div_lt_iff_lt_mul hd).mpr h
  have he := (Nat.le_div_iff_mul_le hd : 1 ≤ a % (2*d) / d ↔ 1*d ≤ a % (2*d))
  rw [Nat.one_mul] at he
  omega

theorem shortColor_on_encoding (u : Word (List A)) (n : Nat) (hp : 0 < n)
    (hr : ∀ r ∈ u.data, fits List.length b r) (hn : u.data.length=n) :
    acc (shortColor b n) (EWord (concrete b) u) ↔ parity u = 1 := by
  unfold acc
  change _ = true ↔ _
  have hw : EWord (concrete b) u = List.replicate u.pre RowSymbol.blank ++
      encodeRows b u.data ++ List.replicate u.post RowSymbol.blank := rfl
  rw [hw]
  change decide (((List.replicate u.pre RowSymbol.blank ++ encodeRows b u.data ++
      List.replicate u.post RowSymbol.blank).foldl (shortStep n) (state n 0 0 0 0)).1.val=n ∧
    ((List.replicate u.pre RowSymbol.blank ++ encodeRows b u.data ++
      List.replicate u.post RowSymbol.blank).foldl (shortStep n) (state n 0 0 0 0)).2.1.val ≥ n+2) = true ↔ _
  rw [decide_eq_true_eq]
  simp only [List.foldl_append,blank_fold]
  have hz : (capVal n 0).val = 0 := by simp [capVal]
  simp only [hz,ite_true,Nat.zero_add]
  rw [rows_fold _ n 0 u.pre (by omega) hr,blank_fold,hn,Nat.zero_add]
  have hcap : (capVal n n).val = n := by simp [capVal]
  simp only [hcap,show ¬ n=0 by omega,if_false,Nat.add_zero,state,true_and,modVal,modulus,parity,hn]
  exact quotient_mod _ _ (by omega)

def exactDomain (b n : Nat) : DFA (RowSymbol A b) :=
  padded b (conj (atLeast b n) (negate (atLeast b (n+1))))

theorem exactDomain_on_encoding (u : Word (List A)) (n : Nat) (hn : u.data ≠ [])
    (hp : 0 < n) (hr : ∀ r ∈ u.data, fits List.length b r) :
    acc (exactDomain b n) (EWord (concrete b) u) ↔ u.data.length=n := by
  unfold exactDomain
  rw [padding_transfer _ _ hn hr,both,negate_ok,atLeast_count _ _ hr,atLeast_count _ _ hr]
  · omega
  · intro w hw
    obtain ⟨hl,_⟩ := (both _ _ _).mp hw
    obtain ⟨rs,hs,hn,he⟩ := (atLeast_ok _ w).mp hl
    exact ⟨rs,by intro hr; simp [hr] at hn; omega,hs,he⟩

def shortClass (b n : Nat) : DFA (RowSymbol A b) :=
  conj (exactDomain b n) (shortColor b n)

theorem shortClass_on_encoding (u : Word (List A)) (n : Nat) (hn : u.data ≠ [])
    (hp : 0 < n) (hr : ∀ r ∈ u.data, fits List.length b r) :
    acc (shortClass b n) (EWord (concrete b) u) ↔ u.data.length=n ∧ parity u=1 := by
  rw [shortClass,both,exactDomain_on_encoding _ _ hn hp hr]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨he,(shortColor_on_encoding u n hp hr he).mp h⟩
  · rintro ⟨he,h⟩
    exact ⟨he,(shortColor_on_encoding u n hp hr he).mpr h⟩

#print axioms shortClass_on_encoding

def anyDFA : List (DFA A) → DFA A
  | [] => always false
  | d::ds => either d (anyDFA ds)

theorem anyDFA_ok (ds : List (DFA A)) (w : List A) :
    acc (anyDFA ds) w ↔ ∃ d ∈ ds, acc d w := by
  induction ds with
  | nil => simp [anyDFA,always,acc]
  | cons d ds ih =>
    rw [anyDFA,either_ok,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨e,he,ha⟩)
      · exact ⟨d,Or.inl rfl,h⟩
      · exact ⟨e,Or.inr he,ha⟩
    · rintro ⟨e,rfl|hm,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e,hm,h⟩

def shortAll (b t : Nat) : DFA (RowSymbol A b) :=
  anyDFA ((List.range (t+1)).map fun n => shortClass b (n+1))

theorem shortAll_on_encoding (u : Word (List A)) (t : Nat) (hn : u.data ≠ [])
    (hr : ∀ r ∈ u.data, fits List.length b r) :
    acc (shortAll b t) (EWord (concrete b) u) ↔
      u.data.length ≤ t+1 ∧ parity u=1 := by
  unfold shortAll
  rw [anyDFA_ok]
  constructor
  · rintro ⟨e,hm,h⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    obtain ⟨he,hp⟩ := (shortClass_on_encoding u (k+1) hn (by omega) hr).mp h
    have hl := List.mem_range.mp hk
    exact ⟨by omega,hp⟩
  · rintro ⟨hl,hp⟩
    let k := u.data.length-1
    have pos : 0 < u.data.length := List.length_pos_iff.mpr hn
    have he : k+1 = u.data.length := by dsimp [k]; omega
    refine ⟨shortClass b (k+1),List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩,?_⟩
    exact (shortClass_on_encoding u (k+1) hn (by omega) hr).mpr ⟨he.symm,hp⟩

def positiveColor (b t : Nat) (testsAt : Nat → DFA A) : DFA (RowSymbol A b) :=
  either (shortAll b t) (longClassifier b t testsAt)

theorem positiveColor_on_encoding (u : Word (List A)) (t : Nat) (f : Nat → DFA A)
    {R : List A → List A → Prop} (hc : ∀ i w, acc (f i) w ↔ TerminalAt R w i)
    (hn : u.data ≠ []) (hr : ∀ r ∈ u.data, fits List.length b r) :
    acc (positiveColor b t f) (EWord (concrete b) u) ↔
      (u.data.length ≤ t+1 ∧ parity u=1) ∨
      (t+1 < u.data.length ∧ score R t u.data % 2 = 1) := by
  rw [positiveColor,either_ok,shortAll_on_encoding _ _ hn hr,
    longClassifier_on_encoding _ _ _ hc hn hr]

theorem positiveColor_compiled [DecidableEq A] {s : List A}
    (d : DFA (Option A × Option A))
    (det : ∀ a b c, sourceRelation d a b → sourceRelation d a c → b=c)
    (f : Nat → DFA A) (hc : ∀ i w, acc (f i) w ↔ TerminalAt (sourceRelation d) w i)
    (t : Nat) (hs : TerminalAt (sourceRelation d) s t)
    {x y : List (RowSymbol A b)} (he : RawEdge b s d x y) :
    ¬ (acc (positiveColor b t f) x ↔ acc (positiveColor b t f) y) := by
  have aux {x y : List (RowSymbol A b)} :
      PullbackEdge (concrete b) s (sourceRelation d) x y →
      ¬ (acc (positiveColor b t f) x ↔ acc (positiveColor b t f) y) := by
    rintro ⟨p,q,hp,ep,eq,rfl,rfl⟩
    have ex : p.data ≠ [] := by cases hp; simp
    have ey : q.data ≠ [] := by cases hp; simp
    have hl : p.data.length = q.data.length := by
      cases hp with
      | pack a b u z xs ys hu ht hz h => simp [lengths h,Nat.add_comm]
    rw [positiveColor_on_encoding _ _ _ hc ex ep,positiveColor_on_encoding _ _ _ hc ey eq]
    by_cases h : p.data.length ≤ t+1
    · have hq : q.data.length ≤ t+1 := by omega
      have hnp : ¬ t+1<p.data.length := by omega
      have hnq : ¬ t+1<q.data.length := by omega
      simp only [h,hq,hnp,hnq,true_and,false_and,or_false]
      have hu := bipartite hp
      have hp0 : parity p<2 := by exact Nat.mod_lt _ (by decide)
      have hq0 : parity q<2 := by exact Nat.mod_lt _ (by decide)
      omega
    · have hq : ¬ q.data.length ≤ t+1 := by omega
      have hnp : t+1<p.data.length := by omega
      have hnq : t+1<q.data.length := by omega
      simp only [h,hq,hnp,hnq,true_and,false_and,false_or]
      have hu := score_step det hp t hs hnp
      omega
  rcases (rawEdge_iff s d x y).mp he with h|h
  · exact aux h
  · exact fun h' => aux h h'.symm

#print axioms positiveColor_compiled
end RawShort
