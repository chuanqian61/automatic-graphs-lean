import RevTests
/- This scanner adapts A07 RawShort to the two-delimiter unshifted clock.
   For exactly n+1 rows use denominator n+2, tick criterion tick=index,
   and index saturation n+1 (hence an exact-domain guard is necessary). -/
namespace RevTests
open History Machines RawScanners RawDegree RevTape RawGrammar RawAssembly RawPositive
open RawShort (State state stateTable modVal modulus capVal capVal_add modVal_add quotient_mod)
variable {Q G : Type}

def stepS (n : Nat) (z : State n) (a : Symbol Q G) : State n :=
  let (idx,accu,ticks,seg) := z
  match a with
  | .blank => (idx, modVal n (accu.val + if idx.val = 0 then 1 else 0),ticks,seg)
  | .head _ => (idx,accu,capVal n 0,modVal n 1)
  | .data c => (idx,accu,capVal n (ticks.val + if c.2.2.2 then 1 else 0),modVal n (seg.val+1))
  | .stop => (capVal n (idx.val+1),
      modVal n (accu.val + if ticks.val = idx.val then seg.val+1 else n+2),
      capVal n 0,modVal n 0)

def short (n : Nat) : A Q G :=
  ⟨_,stateTable n,state n 0 0 0 0,stepS n,fun z => decide (z.2.1.val ≥ n+2)⟩

def tickCount (cs : List (Column Q G)) := (cs.map (fun c => c.2.2.2)).count true

theorem data_fold (cs : List (Column Q G)) (n idx accum t len : Nat) :
    (cs.map Symbol.data).foldl (stepS n) (state n idx accum t len) =
      state n idx accum (t+tickCount cs) (len+cs.length) := by
  induction cs generalizing t len with
  | nil => simp [tickCount]
  | cons c cs ih =>
    have hh : stepS n (state n idx accum t len) (Symbol.data c) =
        state n idx accum (t+if c.2.2.2 then 1 else 0) (len+1) := by
      simp [stepS,state,modVal_add,capVal_add]
    simp only [List.map_cons,List.foldl_cons,hh]
    rw [ih]
    have ht : t+(if c.2.2.2 then 1 else 0)+tickCount cs =
        t+tickCount (c::cs) := by cases hm : c.2.2.2 <;> simp [tickCount,hm] <;> omega
    have hl : len+1+cs.length = len+(c::cs).length := by simp;omega
    rw [ht,hl]

def slim (x : R Q G) := x.tick+2 ≤ x.size

theorem good_slim {x : R Q G} (h : good x) : slim x := by
  obtain ⟨_,hs,_,ht⟩ := h
  unfold slim; omega

theorem row_fold (r : R Q G) (hr : slim r) (n idx a : Nat) (hi : idx<n+1) :
    (row r).foldl (stepS n) (state n idx a 0 0) =
      state n (idx+1) (a+weight (n+2) idx r) 0 0 := by
  unfold slim at hr
  have hcount : tickCount (cols r) = r.tick := by
    simp only [tickCount,cols,col,List.map_map,Function.comp_def]
    exact unary _ _ (by omega)
  have hlen : (cols r).length = r.size-2 := by simp [cols]
  have he : row r = [.head r.payload.1] ++ (cols r).map Symbol.data ++ [.stop] := rfl
  rw [he]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  change stepS n (((cols r).map Symbol.data).foldl (stepS n) (state n idx a 0 1))
    (Symbol.stop : Symbol Q G) = _
  rw [data_fold,hcount,hlen]
  have hidx : (capVal n idx).val = idx := by simp [capVal,Nat.min_eq_left (by omega : idx≤n+1)]
  have htick : (capVal n r.tick).val = idx ↔ r.tick=idx := by
    simp only [capVal]
    by_cases h : r.tick ≤ n+1
    · simp [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega)]
      constructor <;> intro e <;> omega
  have hz : modVal n ((modVal n a).val + (modVal n (1+(r.size-2))).val+1) =
      modVal n (a+r.size) := by
    rw [Nat.add_assoc,modVal_add]
    apply Fin.ext
    simp only [modVal]
    rw [show a + ((1+(r.size-2)) % modulus n + 1) =
      a+1+(1+(r.size-2)) % modulus n by omega, Nat.add_mod_mod]
    rw [Nat.add_assoc a,show 1+(1+(r.size-2))=r.size by omega]
  simp only [Nat.zero_add,stepS,state,hidx]
  by_cases heq : r.tick=idx
  · rw [if_pos (htick.mpr heq),← Nat.add_assoc,hz]
    simp [weight,heq]
  · simp [weight,heq,mt htick.mp heq,modVal_add]

theorem blank_fold (n idx a k : Nat) :
    (List.replicate k (Symbol.blank : Symbol Q G)).foldl (stepS n) (state n idx a 0 0) =
      state n idx (a + if (capVal n idx).val = 0 then k else 0) 0 0 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.foldl_cons]
    have he : stepS n (state n idx a 0 0) (Symbol.blank : Symbol Q G) =
        state n idx (a + if (capVal n idx).val = 0 then 1 else 0) 0 0 := by
      simp [stepS,state,modVal_add]
    rw [he,ih]
    by_cases h : (capVal n idx).val = 0
    · simp only [if_pos h]
      rw [show a+1+k=a+(k+1) by omega]
    · simp [h]

theorem rows_fold (rs : List (R Q G)) (n idx a : Nat)
    (hn : idx+rs.length≤n+1) (hr : ∀ r ∈ rs, slim r) :
    (rs.flatMap row).foldl (stepS n) (state n idx a 0 0) =
      state n (idx+rs.length) (a+total (n+2) idx rs) 0 0 := by
  induction rs generalizing idx a with
  | nil => simp [total]
  | cons r rs ih =>
    have hr' := hr r (by simp)
    have hn' : idx+1+rs.length ≤ n+1 := by simp at hn; omega
    have hi : idx<n+1 := by omega
    simp only [List.flatMap_cons,List.foldl_append]
    rw [row_fold r hr' n idx a hi]
    rw [ih _ _ hn' (fun r hm => hr r (by simp [hm]))]
    simp [total,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem short_slim (u : Layout Q G) (n : Nat) (hu : ∀ x ∈ u.data, slim x) (hn : u.data.length=n+1) :
    acc (short n) (encode u) ↔ LinearDegree.color u = 1 := by
  change decide (((raw u.pre u.data u.post).foldl (stepS n) (state n 0 0 0 0)).2.1.val ≥ n+2) = true ↔ _
  rw [decide_eq_true_eq]
  simp only [raw,List.foldl_append,blank_fold]
  have hz : (capVal n 0).val = 0 := by simp [capVal]
  simp only [hz,ite_true,Nat.zero_add]
  rw [rows_fold _ n 0 u.pre (by omega) hu,blank_fold,hn,Nat.zero_add]
  have hcap : (capVal n (n+1)).val = n+1 := by simp [capVal]
  simp only [hcap,show ¬ n+1=0 by omega,if_false,Nat.add_zero,state,modVal,modulus,LinearDegree.color,hn]
  exact quotient_mod _ _ (by omega)

theorem short_on (u : Layout Q G) (n : Nat) (hu : live u) (hn : u.data.length=n+1) :
    acc (short n) (encode u) ↔ LinearDegree.color u = 1 :=
  short_slim u n (fun _ h => good_slim (hu.2 _ h)) hn

def shortExact (n : Nat) : A Q G := conj (more (n+1)) (conj (negate (more (n+2))) (short n))

theorem more_encode (n : Nat) (u : Layout Q G) :
    acc (more n) (encode u) ↔ n ≤ u.data.length := more_on _ _ _ _

theorem shortExact_slim (u : Layout Q G) (n : Nat) (h : ∀ r ∈ u.data, slim r) :
    acc (shortExact n) (encode u) ↔ u.data.length=n+1 ∧ LinearDegree.color u=1 := by
  rw [shortExact,both,both,more_encode,negate_ok,more_encode]
  by_cases he : u.data.length=n+1
  · rw [short_slim u n h he];simp [he]
  · have hn : ¬(n+1 ≤ u.data.length ∧ ¬ n+2 ≤ u.data.length) := by omega
    rw [← and_assoc]
    simp only [hn,he,false_and]

theorem shortExact_on (u : Layout Q G) (n : Nat) (h : live u) :
    acc (shortExact n) (encode u) ↔ u.data.length=n+1 ∧ LinearDegree.color u=1 :=
  shortExact_slim u n (fun _ hm => good_slim (h.2 _ hm))

def classifier (a : Table (Symbol Q G)) (i j : M Q G) (t : Nat) : A Q G :=
  either (RawShort.anyDFA ((List.range (2*t+5)).map shortExact))
    (conj (more (2*t+6)) (parityTest (tests a i j) (2*t+5) 0))

theorem classifier_on (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t) (u : Layout Q G) (h : live u) :
    acc (classifier a i j t) (encode u) ↔ haltColor m s t u = 1 := by
  rw [classifier,either_ok,RawShort.anyDFA_ok,both,more_encode,haltColor]
  by_cases hl : 2*t+5 < u.data.length
  · rw [if_pos hl]
    have hn : ¬∃ d ∈ (List.range (2*t+5)).map shortExact, acc d (encode u) := by
      rintro ⟨d,hd,hp⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
      have := (shortExact_on u k h).mp hp
      have := List.mem_range.mp hk
      omega
    rw [or_iff_right hn,and_iff_right (by omega)]
    exact parity_on a hi hj t ht (2*t+5) 0 u.pre u.data u.post (by omega) (by omega) h.2
  · rw [if_neg hl,or_iff_left (by rintro ⟨_,_⟩;omega)]
    constructor
    · rintro ⟨d,hd,hp⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
      exact ((shortExact_on u _ h).mp hp).2
    · intro hc
      have hp : 0<u.data.length := List.length_pos_iff.mpr h.1
      exact ⟨_,List.mem_map.mpr ⟨u.data.length-1,List.mem_range.mpr (by omega),rfl⟩,
         (shortExact_on u _ h).mpr ⟨by omega,hc⟩⟩

#print axioms short_on
#print axioms classifier_on
end RevTests
