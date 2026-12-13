import WideBridge

namespace FixedSource
open A07Standard RevTape RawDegree LinearDegree
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)

theorem wide_evenI (b z n : ℕ) (h : b+z+1=2*n) :
    wide S .up b z = first (seed S b) n := by
  simp only [wide,first,frame,History.Row.mk.injEq]; exact ⟨trivial,trivial,by omega⟩

theorem wide_evenZ (b z n : ℕ) (h : b+z+1=2*n) :
    wide S .down b z = last (seed S b) n := by
  simp only [wide,last,frame,History.Row.mk.injEq]; exact ⟨trivial,by omega,by omega⟩

theorem weak_size (x : Row Q) (h : weak x) : (row x).length = x.size := by
  simp [row,cols];unfold weak at h;omega

theorem weak_read (x : Row Q) (h : weak x) (w : List (Sym Q)) :
    readRow (row x ++ w) = some (x,w) := by
  obtain ⟨hs,hl,hy,hw,ht⟩ := h
  have tw : (Tape.encode x.payload.2.state).length ≤ x.size-2 := by rw [Tape.len]; exact hw
  have hlev : (2*x.payload.2.level + 4 - 4)/2 = x.payload.2.level := by omega
  simp only [RawDegree.row,List.cons_append,List.append_assoc,List.singleton_append,readRow,
    List.nil_append,takeData_ok,Option.bind_eq_bind,Option.some_bind]
  simp only [Option.bind_eq_bind,Option.some_bind,cols,
    List.filterMap_map,List.map_map,Function.comp_def,col,extract _ _ tw,extract _ _ hy,
    Tape.recover,unary _ _ hl,unary _ _ ht,hlev,List.length_map,List.length_range]
  rw [show x.size-2+2=x.size by omega]
  rfl

theorem weak_inj {x y : Row Q} (hx : weak x) (hy : weak y) (e : row x=row y) : x=y := by
  have h := weak_read x hx []
  rw [e,weak_read y hy] at h
  exact (Prod.mk.inj (Option.some.inj h)).1.symm

theorem weak_body (l : List (Row Q)) (n k : Nat) (hn : l.length ≤ n) (hl : ∀ r ∈ l, weak r) :
    readBody n (l.flatMap row ++ List.replicate k Symbol.blank) = (l,k) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => simp [readBody]
    | succ n => cases k <;> simp [readBody,readRow,List.replicate_succ]
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hg := hl x (by simp)
      simp only [List.flatMap_cons,List.append_assoc,readBody,weak_read x hg]
      rw [ih n (by simpa using hn) (fun r hr => hl r (by simp [hr]))]

theorem weak_lengths (l : List (Row Q)) (hl : ∀ r ∈ l, weak r) :
    (l.flatMap row).length = (l.map History.Row.size).sum ∧ l.length ≤ (l.flatMap row).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h := hl x (by simp)
    have sz := weak_size x h
    obtain ⟨hs,_⟩ := h
    obtain ⟨h₁,h₂⟩ := ih (fun r hr => hl r (by simp [hr]))
    simp only [List.flatMap_cons,List.length_cons,List.length_append,List.map_cons,List.sum_cons]
    constructor <;> omega

theorem weak_word (u : LayoutQ Q) (h : admissible u) : (encode u).length = spanW u := by
  simp only [encode,Machines.padWord,List.length_append,List.length_replicate,spanW,
    (weak_lengths _ h.2).1]

theorem weak_parse (u : LayoutQ Q) (h : admissible u) : parse (encode u) = u := by
  have ht := (weak_lengths _ h.2).2
  have hl : u.data.length ≤ (encode u).length := by
    simp only [encode,Machines.padWord,List.length_append,List.length_replicate];omega
  obtain ⟨a,l,k⟩ := u
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil h.1
  unfold parse
  rw [strip_ok]
  dsimp only
  rw [weak_body _ _ _ hl h.2]

variable {S}
theorem preZ {xs ys : List (Row Q)} (h : Joint (rules S) xs ys) :
    ∀ r ∈ ys, ¬ anyZ S r := by
  induction h with
  | nil => simp
  | @cons x y xs ys h _ ih =>
    intro r hr he
    rcases List.mem_cons.mp hr with rfl|hr
    · obtain ⟨n,hy,hx,ht,hs,_⟩ := (show J (tape S) r x from h)
      obtain ⟨b,z,rfl⟩ := he
      simp only [wide] at hy ht
      omega
    · exact ih _ hr he

theorem Batch.ok {xs ys : List (Row Q)} (h : Batch S xs ys) :
    (∀ x ∈ xs, anyZ S x) ∧ (∀ y ∈ ys, anyZ S y) ∧ xs.length=2*ys.length ∧
    (xs.map History.Row.size).sum=(ys.map History.Row.size).sum := by
  induction h with
  | nil => simp
  | cons a b c _ e _ ih =>
    simp only [List.forall_mem_cons,List.length_cons,List.map_cons,List.sum_cons]
    exact ⟨⟨a,b,ih.1⟩,⟨c,ih.2.1⟩,by omega,by omega⟩

theorem WideMerge.ok {b : ℕ} {x y : LayoutQ Q} (h : WideMerge S b x y) :
    admissible x ∧ admissible y ∧ spanW x=spanW y := by
  cases h with
  | pack a u z t xs ys ts bs hu hz ht hp j ba =>
    obtain ⟨hxs,hys⟩ := liveJoint j
    obtain ⟨hu',hv',_,he⟩ := ba.ok
    have ht' := anyZ_weak S ht
    have h1 : ∀ r ∈ ts, weak r := fun _ hr => anyZ_weak S (hu' _ hr)
    have h2 : ∀ r ∈ bs, weak r := fun _ hr => anyZ_weak S (hv' _ hr)
    have h3 : ∀ r ∈ xs, weak r := fun _ hr => good_weak (hxs _ (List.mem_append_left _ hr))
    have h4 : ∀ r ∈ ys, weak r := fun _ hr => good_weak (hys _ hr)
    have hs : ((xs++[z]).map History.Row.size).sum=(ys.map History.Row.size).sum := by
      suffices hv : ∀ l k, Joint (rules S) l k → (l.map History.Row.size).sum=(k.map History.Row.size).sum from hv _ _ j
      intro l k hk
      induction hk with
      | nil => rfl
      | cons h _ ih => simp [ih,(clock (tape S) _ _ h).2]
    simp only [List.map_append,sumAppend,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at hs
    constructor
    · simp [admissible,trueI_weak S hu,anyZ_weak S hz,ht',h3,h1]
      intro r hr; rcases hr with h|rfl|rfl|h <;> first | assumption | exact h3 _ h | exact h1 _ h | exact anyZ_weak S hz
    constructor
    · simp [admissible,h4,ht',h2]
      intro r hr; rcases hr with h|rfl|h <;> first | assumption | exact h4 _ h | exact h2 _ h
    · simp only [spanW,List.map_append,sumAppend,List.map_cons,List.sum_cons]
      omega

#print axioms weak_parse
#print axioms WideMerge.ok
end FixedSource
