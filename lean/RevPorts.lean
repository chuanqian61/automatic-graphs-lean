import RevReg
/- Mixed-key positive transfer: the first header may have odd width,
   a bottom terminal may have an unrelated key and odd width, and the
   two discarded suffixes are arbitrary words. No colorer can rely on
   knowledge of either terminal key. J is checked on genuine rows. -/
namespace RevPorts
open History Machines RawScanners RawDegree RevTape RawGrammar RawAssembly RawPositive LinearDegree RevTests
variable {Q G : Type}

def odd : A Q G := ⟨Bool,Machines.boolTable,false,fun b _ => !b,id⟩

theorem odd_on (x : R Q G) (h : slim x) :
    acc odd (row x) ↔ x.size%2=1 := by
  have hp (w : Text Q G) (q : Bool) :
      w.foldl (fun b _ => !b) q = (if w.length % 2 = 1 then !q else q) := by
    induction w generalizing q with
    | nil => simp
    | cons a w ih =>
      rw [List.foldl_cons,ih,List.length_cons]
      split <;> split <;> first | rfl | omega | simp
  have he : (row x).length = x.size := by
    unfold slim at h
    simp [RawDegree.row,cols];omega
  simp [acc,odd,hp,he]

def wide (a : Table (Symbol Q G)) (i j : M Q G) (k : Nat) :=
  if k=0 then either (RevTests.tests a i j k) odd else RevTests.tests a i j k

theorem wide_on (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (k : Nat) (x : R Q G)
    (h : good x) : acc (wide a i j k) (row x) ↔ hit m s k x := by
  have hn : x.size%2≠1 := by obtain ⟨_,hs,_⟩ := h;omega
  unfold wide
  split
  · rw [either_ok,tests_row a hi hj _ _ h,odd_on _ (good_slim h),or_iff_left hn]
  · exact tests_row a hi hj _ _ h

theorem wide_start (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (u : R Q G)
    (hu : I s u ∨ u.size%2=1) (hl : slim u) : acc (wide a i j 0) (row u) := by
  rw [wide,if_pos rfl,either_ok,odd_on _ hl]
  exact hu.imp_left (fun h => (tests_ok a hi hj _ _).mpr ⟨u,⟨u,h,.nil _⟩,rfl⟩)

theorem parity_wide (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t)
    (k l pre : Nat) (xs ts : List (R Q G)) (h : 2*t+4 < l+k)
    (hl : k ≤ xs.length) (hg : ∀ x ∈ xs, good x) :
    acc (parityTest (wide a i j) k l) (raw pre (xs++ts) 0) ↔ hits m s l xs % 2 = 1 := by
  induction k generalizing l pre xs with
  | zero =>
    have he : hits m s l xs=0 := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        have hn : ¬hit m s l x := by
          rintro ⟨_,h',w⟩;have := stop_bound _ _ _ ht h' w;omega
        simp [hits,hn]
    simp [he,parityTest,always,acc]
  | succ k ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [parityTest,List.cons_append,raw_cons,head_on,wide_on a hi hj _ _ (hg _ List.mem_cons_self),
        negate_ok,ih (l+1) 0 xs (by omega) (by simp at hl;omega) (fun _ hy => hg _ (List.mem_cons_of_mem _ hy))]
      by_cases hp : hit m s l x
      · simp only [hits,if_pos hp,hp,if_true,true_and]; omega
      · simp [hits,hp]

theorem shift (m : Tape.Machine Q G) (s : Tape.Config Q G)
    {xs ys : List (R Q G)} (j : Joint (original m s) xs ys) (i : Nat) :
    hits m s i ys = hits m s (i+1) xs := by
  induction j generalizing i with
  | nil => rfl
  | @cons x y xs ys h _ ih =>
    change J m y x at h
    rw [hits,hits,shifted_hit m s i h,ih (i+1)]

theorem shifted {m : Tape.Machine Q G} {s : Tape.Config Q G}
    {xs ys : List (R Q G)} (j : Joint (original m s) xs ys) (r : R Q G)
    (hr : r.size = r.tick + 2) (d l : Nat) (hd : d=l+ys.length+2) :
    total d l (ys++[r]) = total d (l+1) xs + d := by
  induction j generalizing l with
  | nil => simp [total,weight];simp at hd;omega
  | @cons x y xs ys h _ ih =>
    obtain ⟨ht,hs⟩ := RevTape.clock m y x h
    have hw : weight d l y = weight d (l+1) x := by simp [weight,ht,hs]
    simp only [List.cons_append,total,hw,ih (l+1) (by simp at hd;omega)]
    omega

def body (a : Table (Symbol Q G)) (i j : M Q G) (t : Nat) : A Q G :=
  either (RawShort.anyDFA ((List.range (2*t+5)).map shortExact))
    (conj (more (2*t+6)) (parityTest (wide a i j) (2*t+5) 0))

theorem body_on (a : Table (Symbol Q G)) (i j : M Q G) (t : Nat)
    (u : Layout Q G) (hl : u.data ≠ []) (hs : ∀ r ∈ u.data, slim r) :
    acc (body a i j t) (encode u) ↔
      (if 2*t+5 < u.data.length then acc (parityTest (wide a i j) (2*t+5) 0) (encode u)
       else LinearDegree.color u = 1) := by
  rw [body,either_ok,RawShort.anyDFA_ok,both,more_encode]
  split
  · have hn : ¬∃ d ∈ (List.range (2*t+5)).map shortExact, acc d (encode u) := by
      rintro ⟨d,hd,hp⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
      have := (shortExact_slim u k hs).mp hp
      have := List.mem_range.mp hk
      omega
    rw [or_iff_right hn,and_iff_right (by omega)]
  · rw [or_iff_left (by rintro ⟨_,_⟩;omega)]
    constructor
    · rintro ⟨d,hd,hp⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
      exact ((shortExact_slim u _ hs).mp hp).2
    · intro hc
      have hp : 0<u.data.length := List.length_pos_iff.mpr hl
      exact ⟨_,List.mem_map.mpr ⟨u.data.length-1,List.mem_range.mpr (by omega),rfl⟩,
         (shortExact_slim u _ hs).mpr ⟨by omega,hc⟩⟩

theorem separate_core (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t)
    (pre : Nat) (u r : R Q G) (xs ys : List (R Q G))
    (hu : I s u ∨ u.size%2=1) (hs : slim u) (hu0 : u.tick=0) (hr : r.size=r.tick+2)
    (h : Joint (original m s) xs ys) :
    ¬(acc (body a i j t) (raw pre (u::xs) 0) ↔ acc (body a i j t) (raw (pre+u.size) (ys++[r]) 0)) := by
  let x : Layout Q G := ⟨pre,u::xs,0⟩
  let y : Layout Q G := ⟨pre+u.size,ys++[r],0⟩
  obtain ⟨hx,hy⟩ := liveJoint h
  have hv : ∀ z ∈ x.data, slim z := by
    intro z hz; rcases List.mem_cons.mp hz with rfl|hz
    · exact hs
    · exact good_slim (hx _ hz)
  have hw : ∀ z ∈ y.data, slim z := by
    intro z hz; rcases List.mem_append.mp hz with hz|hz
    · exact good_slim (hy _ hz)
    · obtain rfl := List.mem_singleton.mp hz;unfold slim;omega
  change ¬(acc _ (encode x) ↔ acc _ (encode y))
  rw [body_on a i j t x (by simp [x]) hv,body_on a i j t y (by simp [y]) hw]
  have e := jointLength _ h
  simp only [x,y,List.length_cons,List.length_append,List.length_nil,e]
  by_cases hl : 2*t+5 < ys.length+1
  · rw [if_pos hl,if_pos hl]
    change ¬(acc (parityTest _ _ _) (raw pre (u::xs) 0) ↔ acc (parityTest _ _ _) (raw _ (ys++[r]) 0))
    rw [parity_wide a hi hj t ht (2*t+5) 0 (pre+u.size) ys [r] (by omega) (by omega) hy,shift m s h 0]
    rw [raw_cons,parityTest,head_on,and_iff_right (wide_start a hi hj _ hu hs),negate_ok]
    have hp := parity_wide a hi hj t ht (2*t+4) 1 0 xs [] (by omega) (by omega) hx
    rw [List.append_nil] at hp
    rw [hp]
    intro eq; have hn := fun ha => (eq.mpr ha) ha; exact hn (eq.mp hn)
  · rw [if_neg hl,if_neg hl]
    simp only [color,List.length_append,List.length_nil,List.length_cons,e]
    have hua : weight (ys.length+1+1) 0 u = u.size := by simp [weight,hu0]
    rw [total,hua,shifted h r hr _ 0 (by omega),← Nat.add_assoc pre u.size, ← Nat.add_assoc (pre+u.size),
      Nat.add_div_right _ (by omega)]
    exact (show ∀ l : Nat, ¬(l%2=1 ↔ (l+1)%2=1) by intro l h; by_cases h1 : l%2=1; have := h.mp h1; omega; exact h1 (h.mpr (by omega))) _

#print axioms separate_core
end RevPorts
