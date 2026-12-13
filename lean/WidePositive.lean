import RevPorts
import WideDecode
import JCompiler
namespace FixedSource
open A07Standard RevTape RawDegree LinearDegree Machines RevTests
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)

theorem switchSeed {T G : Type} {m : Tape.Machine T G} {s : Tape.Config T G}
    (s' : Tape.Config T G) {xs ys : List (R T G)} (h : Joint (LinearDegree.original m s) xs ys) :
    Joint (LinearDegree.original m s') xs ys := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem wide_begin {b : ℕ} {x : Row Q} (h : trueI S b x) :
    (I (seed S b) x ∨ x.size%2=1) ∧ slim x ∧ x.tick=0 := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨?_,by simp [slim,wide],rfl⟩
  by_cases hp : (b+z+7)%2=1
  · exact .inr hp
  · let n := (b+z+1)/2
    have hn : b+z+1=2*n := by dsimp [n];omega
    exact .inl ⟨n,by rw [width];omega,wide_evenI S b z n hn⟩

theorem wide_separates (a : Table (Sym Q)) (q : Table (FoldedTape.State Q))
    (g : Table (FoldedTape.Cell TapeAlphabet)) (b : ℕ) (f : DFA (Sym Q))
    (hf : ∀ x, weak x → (acc f (row x) ↔ anyZ S x)) (t : ℕ)
    (ht : History.TerminalAt (Frames.step (Tape.next (tape S))) (seed S b) t)
    {x y : List (Sym Q)} (h : WideRaw S b x y) :
    let d := cut f (RevPorts.body a (RawEnds.initial a (seed S b)) (JCompiler.scanner q g (tape S)) t)
    ¬(acc d x ↔ acc d y) := by
  obtain ⟨x,y,e,rfl,rfl⟩ := h
  obtain ⟨hx,hy,_⟩ := e.ok
  cases e with
  | pack p u z r xs ys ts bs hu hz hr hp j _ =>
    have np : ∀ w ∈ u::xs, ¬ acc f (row w) := fun w hw =>
      mt (hf w (hx.2 w (List.mem_append_left _ hw))).mp (hp w hw)
    have nq : ∀ w ∈ ys, ¬ acc f (row w) := fun w hw =>
      mt (hf w (hy.2 w (List.mem_append_left _ hw))).mp (preZ j w hw)
    have hr' : r.size=r.tick+2 := by obtain ⟨_,_,rfl⟩ := hr;rfl
    let d := RevPorts.body a (RawEnds.initial a (seed S b)) (JCompiler.scanner q g (tape S)) t
    change ¬(acc (cut f d) (raw p ((u::xs)++z::r::ts) 0) ↔ acc (cut f d) (raw (p+u.size) (ys++r::bs) 0))
    rw [cut_on _ _ _ _ _ _ np ((hf _ (anyZ_weak S hz)).mpr hz),
        cut_on _ _ _ _ _ _ nq ((hf _ (anyZ_weak S hr)).mpr hr)]
    obtain ⟨h₀,hs,h₁⟩ := wide_begin S hu
    exact RevPorts.separate_core a (RawEnds.init_ok a (seed S b)) (JCompiler.scanner_ok q g (tape S))
      t ht p u r _ _ h₀ hs h₁ hr' (switchSeed (seed S b) j)

theorem wide_positive (a : Table (Sym Q)) (q : Table (FoldedTape.State Q))
    (g : Table (FoldedTape.Cell TapeAlphabet)) (b : ℕ) (f : DFA (Sym Q))
    (hf : ∀ x, weak x → (acc f (row x) ↔ anyZ S x))
    (hh : ∃ n, Frames.run (Tape.next (tape S)) (seed S b) n=none) :
    ∃ d, PortsRC.cover (universal _) (WideRaw S b) [d,RawPositive.negate d] := by
  have h := (Frames.halting Tape.width (seed S b) (Tape.next (tape S))).symm.trans
    (Frames.bcl Tape.width (seed S b) _ (Frames.functional (Tape.next (tape S))))
  obtain ⟨t,ht⟩ := h.mp hh
  have hc := twoCover _ (WideRaw S b) (wide_separates S a q g b f hf t ht)
  exact ⟨_,(PortsRC.symm_cover _ _ _).mp hc⟩

#print axioms wide_positive
end FixedSource
