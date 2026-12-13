import Enumeration

namespace Machines
abbrev Bits := List Bool
abbrev Chain := List Bits

def wt : Bits → Nat
  | [] => 0
  | b::w => wt w + b.toNat

def included : Bits → Bits → Prop
  | [],[] => True
  | x::xs,y::ys => (x = true → y = true) ∧ included xs ys
  | _,_ => False

theorem included_self (x : Bits) : included x x := by
  induction x with
  | nil => trivial
  | cons b xs ih => exact ⟨id,ih⟩

theorem included_total_on_chain (c : Chain) (h : c.Pairwise included)
    (x y : Bits) (hx : x ∈ c) (hy : y ∈ c) :
    included x y ∨ included y x := by
  induction c with
  | nil => simp at hx
  | cons a c ih =>
    obtain ⟨ha,hc⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with hxa|hx
    · subst x
      rcases List.mem_cons.mp hy with hya|hy
      · subst y
        exact Or.inl (included_self a)
      · exact Or.inl (ha _ hy)
    · rcases List.mem_cons.mp hy with hya|hy
      · subst y
        exact Or.inr (ha _ hx)
      · exact ih hc hx hy

def chainOK (n : Nat) (c : Chain) : Prop :=
  c ≠ [] ∧ (∀ x ∈ c, x.length = n) ∧ c.Pairwise included ∧
  ∃ r, c.length + 2*r = n+1 ∧ c.map wt = List.range' r c.length

private def lo (c : Chain) : Chain := c.map (false :: ·)
private def hi (c : Chain) : Chain := c.map (true :: ·)

def liftChain (c : Chain) : List Chain :=
  match c.getLast? with
  | none => []
  | some x =>
    let u := c.dropLast
    (lo c ++ [true::x]) :: if u = [] then [] else [hi u]

def symChains : Nat → List Chain
  | 0 => [[[]]]
  | n+1 => (symChains n).flatMap liftChain

def bitWords : Nat → List Bits
  | 0 => [[]]
  | n+1 => lo (bitWords n) ++ hi (bitWords n)

theorem mem_bitWords (n : Nat) (w : Bits) : w ∈ bitWords n ↔ w.length=n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [bitWords]
  | succ n ih =>
    cases w with
    | nil => simp [bitWords,lo,hi]
    | cons b w =>
      cases b <;> simp [bitWords,lo,hi,List.mem_map,ih]

private theorem lift_eq (c : Chain) (h : c ≠ []) :
    liftChain c =
      (lo c ++ [true::c.getLast h]) :: if c.dropLast = [] then [] else [hi c.dropLast] := by
  simp [liftChain,List.getLast?_eq_getLast h]

private theorem split_chain {u : Chain} {x : Bits} {n : Nat} (h : chainOK n (u ++ [x])) :
    chainOK (n+1) (lo (u++[x]) ++ [true::x]) ∧
      (u ≠ [] → chainOK (n+1) (hi u)) := by
  obtain ⟨_,hwidth,hchain,r,hlen,hrank⟩ := h
  have hmap : u.map wt = List.range' r u.length := by
    rw [List.map_append,List.map_cons,List.map_nil,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
      List.range'_1_concat] at hrank
    exact List.append_inj_left' hrank (by simp)
  have hx : wt x = r + u.length := by
    rw [List.map_append,List.map_cons,List.map_nil,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
      List.range'_1_concat] at hrank
    have he := List.append_inj_right hrank (by simp)
    exact List.head_eq_of_cons_eq he
  have hc := List.pairwise_append.mp hchain
  have hlo : (lo (u ++ [x])).map wt = List.range' r (u.length+1) := by
    simpa [lo,List.map_map,Function.comp_def,wt] using hrank
  constructor
  · refine ⟨by simp,?_,?_,r,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        simp [hwidth y hy]
      · have he : z = true::x := List.mem_singleton.mp hz
        subst z
        exact congrArg (· + 1) (hwidth x (by simp))
    · apply List.pairwise_append.mpr
      refine ⟨hchain.map _ (fun a b h => ⟨id,h⟩),by simp,?_⟩
      intro a ha b hb
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      have he : b = true::x := List.mem_singleton.mp hb
      subst b
      apply And.intro (by simp)
      rcases List.mem_append.mp hy with hy|hy
      · exact hc.2.2 y hy x (by simp)
      · exact (List.mem_singleton.mp hy).symm ▸ included_self x
    · simp [lo] at hlen ⊢
      omega
    · rw [List.map_append,hlo]
      simp [lo,List.range'_1_concat,hx,wt,Nat.add_assoc]
  · intro hu
    refine ⟨by simpa [hi],?_,hc.1.map _ (fun a b h => ⟨id,h⟩),r+1,?_,?_⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      simp [hwidth y (List.mem_append_left _ hy)]
    · simp [hi] at hlen ⊢
      omega
    · simp only [hi,List.map_map,List.length_map,Function.comp_def,wt,Bool.toNat_true]
      change u.map ((· + 1) ∘ wt) = _
      rw [← List.map_map,hmap,← List.range'_succ_left]

theorem lifted_chains_ok (n : Nat) (c : Chain) (h : chainOK n c) :
    ∀ x ∈ liftChain c, chainOK (n+1) x := by
  have hn := h.1
  let u := c.dropLast
  let last := c.getLast hn
  have hc : u ++ [last] = c := List.dropLast_concat_getLast hn
  have hc' : chainOK n (u++[last]) := by rw [hc]; exact h
  have hs := split_chain hc' 
  intro x hx
  rw [lift_eq c hn] at hx
  change x ∈ (lo c ++ [true::last]) :: (if u = [] then [] else [hi u]) at hx
  rcases List.mem_cons.mp hx with rfl|hx
  · simpa only [hc] using hs.1
  · by_cases he : u = []
    · simp [he] at hx
    · have hx' : x = hi u := by simpa [he] using hx
      exact hx'.symm ▸ hs.2 he

theorem symChains_ok (n : Nat) : ∀ c ∈ symChains n, chainOK n c := by
  induction n with
  | zero =>
    intro c hc
    have he : c = [[]] := List.mem_singleton.mp hc
    subst c
    simp [chainOK,List.range'_succ,wt]
  | succ n ih =>
    intro x hx
    obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp hx
    exact lifted_chains_ok n c (ih c hc) x hx

private def doubled (xs : Chain) : Chain := xs.flatMap (fun x => [false::x,true::x])

private theorem doubled_perm (xs : Chain) : List.Perm (doubled xs) (lo xs ++ hi xs) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    change List.Perm ((false::x) :: (true::x) :: doubled xs) (lo (x::xs) ++ hi (x::xs))
    simp only [lo,hi,List.map_cons,List.cons_append]
    exact (ih.cons (true::x)).cons (false::x) |>.trans (List.perm_middle.symm.cons (false::x))

private theorem liftChain_perm (c : Chain) (h : c ≠ []) :
    List.Perm (liftChain c).flatten (doubled c) := by
  let u := c.dropLast
  let x := c.getLast h
  have he : u ++ [x] = c := List.dropLast_concat_getLast h
  rw [lift_eq c h]
  have hfl : (((lo c ++ [true::x]) :: (if u=[] then [] else [hi u])) : List Chain).flatten =
      lo c ++ (true::x)::hi u := by
    by_cases hu : u=[]
    · simp [hu,hi]
    · simp [hu]
  change List.Perm (((lo c ++ [true::x]) :: (if u=[] then [] else [hi u])) : List Chain).flatten (doubled c)
  rw [hfl]
  have hhi : hi c = hi u ++ [true::x] := by rw [← he]; simp [hi]
  have hh : List.Perm ((true::x)::hi u) (hi c) := by rw [hhi]; exact (List.perm_append_singleton (true::x) (hi u)).symm
  exact (hh.append_left (lo c)).trans (doubled_perm c).symm

private theorem lift_chains_perm (cs : List Chain) (h : ∀ c ∈ cs, c ≠ []) :
    List.Perm (cs.flatMap liftChain).flatten (doubled cs.flatten) := by
  induction cs with
  | nil => exact List.Perm.nil
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.flatten_append,List.flatten_cons,doubled,List.flatMap_append]
    exact (liftChain_perm c (h c (by simp))).append (ih (fun d hd => h d (by simp [hd])))

theorem symChains_perm (n : Nat) : List.Perm (symChains n).flatten (bitWords n) := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    exact (lift_chains_perm (symChains n) (fun c hc => (symChains_ok _ _ hc).1)).trans
      ((ih.flatMap_right _).trans (doubled_perm (bitWords n)))

theorem chain_count_mid (n : Nat) (c : Chain) (h : chainOK n c) :
    (c.filter (fun x => decide (wt x=n/2))).length = 1 := by
  obtain ⟨hne,_,_,r,hr,hmap⟩ := h
  have hn : 0 < c.length := List.length_pos_iff.mpr hne
  have hl : r ≤ n/2 := by omega
  let m := n/2-r
  have hh : m < c.length := by dsimp [m]; omega
  have he : r+m = n/2 := by dsimp [m]; omega
  have hp : c.length = m+1+(c.length-(m+1)) := by omega
  have ha : ∀ r q, (List.range' r q).filter (fun x => decide (x=n/2)) = [] ↔
      ¬ (r ≤ n/2 ∧ n/2 < r+q) := by
    intro s q
    rw [List.filter_eq_nil_iff]
    simp only [decide_eq_true_eq,List.mem_range',Nat.one_mul]
    constructor
    · intro h hl
      exact h (n/2) ⟨n/2-s,by omega,by omega⟩ rfl
    · intro h a hm he
      obtain ⟨i,hi,he'⟩ := hm
      exact h ⟨by omega,by omega⟩
  have hf : (List.range' r c.length).filter (fun x => decide (x=n/2)) = [n/2] := by
    rw [hp,← List.range'_append_1,List.range'_1_concat,he,List.filter_append,List.filter_append]
    have h1 := (ha r m).mpr (by omega)
    have h2 := (ha (r+(m+1)) (c.length-(m+1))).mpr (by omega)
    simp [h1,h2,he]
  have hg : (c.map wt).filter (fun x => decide (x=n/2)) = [n/2] := hmap ▸ hf
  rw [List.filter_map] at hg
  have hlen := congrArg List.length hg
  simpa using hlen

private theorem filter_chain_sum (n : Nat) (cs : List Chain)
    (h : ∀ c ∈ cs, chainOK n c) :
    (cs.flatten.filter (fun x => decide (wt x=n/2))).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons]
    rw [chain_count_mid n c (h c (by simp)),ih (fun d hd => h d (by simp [hd]))]
    omega

/-- Pascal's binomial coefficients, defined without nonstandard dependencies. -/
def binom : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => binom n k + binom n (k+1)

@[simp] private theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

private theorem filter_false {T : Type} (l : List T) : l.filter (fun _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem count_rank (n r : Nat) : ((bitWords n).filter (fun x => decide (wt x=r))).length = binom n r := by
  induction n generalizing r with
  | zero => cases r <;> simp [bitWords,binom,wt]
  | succ n ih =>
    cases r with
    | zero =>
      change ((lo (bitWords n) ++ hi (bitWords n)).filter _).length = _
      simp [lo,hi,List.filter_append,List.filter_map,Function.comp_def,wt,ih,binom,filter_false]
    | succ r =>
      change ((lo (bitWords n) ++ hi (bitWords n)).filter _).length = _
      simp only [lo,hi,List.filter_append,List.length_append,List.filter_map,
        Function.comp_def,List.length_map,wt,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,
        Nat.add_one,Nat.succ.injEq]
      rw [ih,ih]
      simp [binom,Nat.add_comm]

theorem symmetric_chain_count (n : Nat) : (symChains n).length = binom n (n/2) := by
  rw [← filter_chain_sum n (symChains n) (symChains_ok n),← count_rank]
  exact ((symChains_perm n).filter _).length_eq

#print axioms symChains_ok
#print axioms symChains_perm
#print axioms symmetric_chain_count
end Machines
