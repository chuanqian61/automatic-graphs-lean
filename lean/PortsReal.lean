import PortsBuild
import PortsGeometry

namespace FixedSource
open A07Standard RevTape RawDegree PortsFront PortsTrace Machines
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)

def phaseCode : Phase → Fin 5
  | .up => 0
  | .a => 1
  | .b => 2
  | .c => 3
  | .down => 4

def symbolCode : Sym Q → Option (Option (Fin 5 ⊕ Col Q))
  | .blank => none
  | .head p => some (some (.inl (phaseCode p)))
  | .data c => some (some (.inr c))
  | .stop => some none

theorem symbol_inj : Function.Injective (symbolCode (Q:=Q)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [symbolCode]
  rename_i p q
  cases p <;> cases q <;> first | rfl | contradiction

noncomputable def alphabet [Fintype Q] : Table (Sym Q) := by
  letI : Fintype (FoldedTape.Cell TapeAlphabet) :=
    Fintype.ofInjective (fun c => (c.pos,c.neg,c.origin))
      (by intro x y; cases x;cases y; simp)
  letI := Fintype.ofInjective (symbolCode (Q:=Q)) symbol_inj
  exact witnessTable (Sym Q)

variable [DecidableEq (Pair Q)] (d : DFA (Pair Q))
def original (b : ℕ) (x y : List (Sym Q)) : Prop :=
  x.length = y.length ∧ ∃ k z v,
    x.zip y = List.replicate k (.blank,.blank) ++ packet S b z ++ v ∧ acc d v

theorem port_iff (a : Table (Sym Q)) (b : ℕ) (x y : List (Sym Q)) :
    PortsRC.port (choose S d a b) (src (combined S d)) (dst (combined S d)) x y ↔
    original S d b x y := by
  rw [choose,port_exact _ _ _ _ _ _ _ _ (match_omega ..) (match_alpha ..),
    FixedBlocks.sameLengthEdge,and_assoc,exact_selected]
  simp only [original,packet_exact]

theorem fixed_color (a : Table (Sym Q)) (b : ℕ) :
    regularColor (choose S d a b) (PortsRC.arcs a (src (combined S d)) (dst (combined S d))) ↔
      ∃ cs, PortsRC.cover (universal (Sym Q)) (original S d b) cs := by
  rw [PortsRC.arcs_iff (PortsTrace.alphabet (prod a a) (combined S d))]
  have he : PortsRC.port (choose S d a b) (src (combined S d)) (dst (combined S d)) =
      original S d b := by funext x y; exact propext (port_iff S d a b x y)
  rw [he]

theorem distinct :
    ((Sum.inl 4 : (combined S d).S),(letters S).omega) ≠
      (.inl 5,(letters S).alpha) ∧
    ((Sum.inl 4 : (combined S d).S),(letters S).omega) ≠
      (.inl 5,(letters S).beta) ∧
    ((Sum.inl 5 : (combined S d).S),(letters S).alpha) ≠
      (.inl 5,(letters S).beta) :=
  distinct_letters (transient4 (letters S) d) (match_omega ..) (letters S).ha

/-- Actual tape, actual source key, actual filter. A suffix is only required
to be accepted by the chosen fixed suffix scanner. This theorem makes no
assumption about the source program, and asserts no merger correctness. -/
theorem fixed_program :
    ∃ (T : Type) (_ : Fintype T) (M : FoldedTape.Source T TapeAlphabet)
      (a : Table (Sym T)) (_ : DecidableEq (Pair T)),
    (∀ b, bounded M b ↔ A07Standard.halts b) ∧
    (∀ b c x y k, init M b x → term M c y → Walk (tape M) k x y → b=c) ∧
    (∀ e : DFA (Pair T), ∀ b,
      regularColor (choose M e a b) (PortsRC.arcs a (src (combined M e)) (dst (combined M e))) ↔
      ∃ cs, PortsRC.cover (universal (Sym T)) (original M e b) cs) ∧
    (∀ b, ¬ A07Standard.halts b → ∀ n, b<n →
      Walk (tape M) (2*n+4) (first (seed M b) n) (last (seed M b) n) ∧
      ∀ (e : DFA (Pair T)) k c v, acc e v →
        (acc (choose M e a c) (trace (combined M e) (combined M e).init
          (List.replicate k (.blank,.blank) ++ (RawDegree.row (first (seed M b) n)).map pairAt ++ v))
        ↔ c=b)) := by
  classical
  obtain ⟨T,hT,M,hh,hn,hr⟩ := fixed_reversible
  letI := hT
  let a := alphabet (Q:=T)
  letI := a.eq
  exact ⟨T,hT,M,a,inferInstance,hh,hr,fun e b => fixed_color M e a b,
    fun b hb n hn' => ⟨hn b hb n hn',fun e k c v => actual_filter M e a k b c n (by omega) v⟩⟩

#print axioms fixed_color
#print axioms fixed_program
end FixedSource
