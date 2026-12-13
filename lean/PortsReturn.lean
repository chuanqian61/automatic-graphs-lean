import PortsSource

namespace FixedSource
open RevTape A07Standard

variable {T G : Type}

/-- Stack certificates arise only by genuine forward steps from the seed;
the inverse step pops one such certificate without changing its origin. -/
inductive From (m : Tape.Machine T G) (s : Tape.Config T G) : Body T G → Prop
  | seed : From m s (RevTape.empty s)
  | step {x y} : From m s x → Push m x y → From m s y

theorem pop_origin {m : Tape.Machine T G} {s : Tape.Config T G} {x y : Body T G}
    (h : From m s x) (k : Push m y x) : From m s y := by
  cases h with
  | seed =>
    have he := k.2.1
    simp [RevTape.empty] at he
  | step h a => exact push_bwd m k a ▸ h

theorem step_origin {m : Tape.Machine T G} {s : Tape.Config T G} {u v : R T G}
    (h : From m s u.payload.2) (j : J m u v) : From m s v.payload.2 := by
  obtain ⟨n,_,_,_,_,_,_,k⟩ := j
  have aux {x y : Cell T G} (hy : Motion m n x y) (hx : From m s x.2) :
      From m s y.2 := by
    cases hy with
    | go _ a => exact .step hx a
    | pop a => exact pop_origin hx a
    | _ => exact hx
  exact aux k h

theorem walk_origin {m : Tape.Machine T G} {s : Tape.Config T G} {u v : R T G} {k : ℕ}
    (h : From m s u.payload.2) (w : Walk m k u v) : From m s v.payload.2 := by
  induction w with
  | nil => exact h
  | cons j _ ih => exact ih (step_origin h j)

theorem unique_origin {m : Tape.Machine T G} {s z : Tape.Config T G}
    (h : From m s (RevTape.empty z)) : s=z := by
  generalize h0 : RevTape.empty z = b at h
  cases h with
  | seed => exact (congrArg Body.state h0).symm
  | step _ a =>
    have he := a.2.1
    rw [←h0] at he
    simp [RevTape.empty] at he

theorem no_key_change {m : Tape.Machine T G} {s z : Tape.Config T G}
    {u v : R T G} {k : ℕ} (hi : I s u) (hz : Z z v) (w : Walk m k u v) : s=z := by
  obtain ⟨n,_,rfl⟩ := hi
  obtain ⟨j,_,rfl⟩ := hz
  exact unique_origin (s:=s) (z:=z) (walk_origin (s:=s) (.seed) w)

variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)
abbrev tape := FoldedTape.folded S
abbrev Row (Q : Type) := R (FoldedTape.State Q) (FoldedTape.Cell TapeAlphabet)

/-- Exclude precisely those initial widths with no first padding cell.
The machine and its reversible step relation do not depend on b. -/
def init (b : ℕ) (x : Row Q) :=
  I (seed S b) x ∧ b+4 < x.size-2
def term (b : ℕ) (x : Row Q) :=
  Z (seed S b) x ∧ b+4 < x.size-2

def bounded (b : ℕ) :=
  ∃ L : ℕ, ∀ (x y : Row Q) (k : ℕ), init S b x → Walk (tape S) k x y → k ≤ L

theorem genuine_return {b a k : ℕ} {x y : Row Q}
    (hi : init S b x) (hz : term S a y) (w : Walk (tape S) k x y) : b = a :=
  injective S (no_key_change hi.1 hz.1 w)

theorem finite_side {b : ℕ} (h : ∃ k, Frames.run (Tape.next (tape S)) (seed S b) k = none) :
    ∃ t, History.TerminalAt (Frames.step (Tape.next (tape S))) (seed S b) t ∧
      ∀ x y k, init S b x → Walk (tape S) k x y → k ≤ 2*t+4 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨t,ht⟩ := History.ofGap (R:=Frames.step (Tape.next (tape S))) (x:=seed S b) (n:=k)
    (fun hc => (Frames.operational ..).mp hc hk)
  exact ⟨t,ht,fun _ _ _ hi hw => stop_bound _ _ _ ht hi.1 hw⟩

theorem infinite_side {b : ℕ} (h : ¬ ∃ k, Frames.run (Tape.next (tape S)) (seed S b) k = none)
    (n : ℕ) (hn : b < n) :
    init S b (first (seed S b) n) ∧ term S b (last (seed S b) n) ∧
    Walk (tape S) (2*n+4) (first (seed S b) n) (last (seed S b) n) := by
  obtain ⟨hi,hz,hw⟩ := traverse (tape S) (seed S b) n
    (fun hh => h ⟨_,hh⟩) (by rw [width]; omega)
  have he : b+4 < 2*n+6-2 := by omega
  exact ⟨⟨hi,he⟩,⟨hz,he⟩,hw⟩

theorem bounded_iff (b : ℕ) :
    bounded S b ↔ ∃ k, Frames.run (Tape.next (tape S)) (seed S b) k = none := by
  constructor
  · rintro ⟨L,hL⟩
    by_contra h
    obtain ⟨hi,_,hw⟩ := infinite_side S h (b+L+1) (by omega)
    have := hL _ _ _ hi hw
    omega
  · intro h
    obtain ⟨t,_,ht⟩ := finite_side S h
    exact ⟨_,ht⟩

/-- One finite machine, selected by the unary source only; we do not
supply any cutoff depending on whether a particular input halts. -/
theorem fixed_reversible : ∃ (Q : Type) (_ : Fintype Q) (S : FoldedTape.Source Q TapeAlphabet),
    (∀ b, bounded S b ↔ A07Standard.halts b) ∧
    (∀ b, ¬ A07Standard.halts b → ∀ n, b < n →
      Walk (tape S) (2*n+4) (first (seed S b) n) (last (seed S b) n)) ∧
    (∀ b a x y k, init S b x → term S a y → Walk (tape S) k x y → b=a) := by
  obtain ⟨T,hT,m,hm⟩ := calibrated
  exact ⟨T,hT,m,fun b => (bounded_iff m b).trans (hm b),
    fun b hb n hn => (infinite_side m (mt (hm b).mp hb) n hn).2.2,
    fun _ _ _ _ _ => genuine_return m⟩

theorem source_complete : ∃ (Q : Type) (_ : Fintype Q) (S : FoldedTape.Source Q TapeAlphabet),
    REPred (bounded S) ∧ ∀ p : ℕ → Prop, REPred p → Reduces p (bounded S) := by
  obtain ⟨T,hT,m,hm,_⟩ := fixed_reversible
  refine ⟨T,hT,m,halts_re.of_eq (fun n => (hm n).symm),?_⟩
  intro p hp
  obtain ⟨f,hf,h⟩ := fixedInput_manyOne hp
  exact ⟨f,hf,fun n => (h n).trans (hm _).symm⟩

#print axioms no_key_change
#print axioms fixed_reversible
#print axioms source_complete
end FixedSource
