import PortsCells
import PortsFront
import StandardGraphWitness

namespace FixedSource
open A07Standard RevTape RawDegree PortsFront PortsTrace Machines
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)
abbrev Pair (Q : Type) := Sym Q × Sym Q

def letters : Letters (Pair Q) where
  gap := (.blank,.blank)
  start := (.head .up,.blank)
  info := (firstData S false,.blank)
  omega := (fourth S false,.blank)
  alpha := (alpha S false,.blank)
  beta := (beta false,.blank)
  stop := (.stop,.blank)
  hg := by intro h; cases h
  ha := by intro h; cases h
  hb := by intro h; cases h

def pairAt (x : Sym Q) : Pair Q := (x,.blank)
def packet (b z : ℕ) : List (Pair Q) := (header S .up false b (z+1)).map pairAt

theorem packet_exact (k b z : ℕ) (v : List (Pair Q)) :
    PortsFront.raw (letters S) k b z v =
      List.replicate k (.blank,.blank) ++ packet S b z ++ v := by
  simp [PortsFront.raw,letters,packet,header,pairAt,List.append_assoc,List.map_replicate,
    List.replicate_succ]

theorem actual_start (k b n : ℕ) (h : b<2*n) (v : List (Pair Q)) :
    List.replicate k (.blank,.blank) ++ (RawDegree.row (first (seed S b) n)).map pairAt ++ v =
      PortsFront.raw (letters S) k b (2*n-b-1) v := by
  rw [packet_exact,initial_shape S _ _ h,packet,show 2*n-b-1+1=2*n-b by omega]

variable [DecidableEq (Pair Q)] (d : DFA (Pair Q))
abbrev combined := front (letters S) d
def choose (a : Table (Sym Q)) (b : ℕ) :=
  filtered (prod a a) (combined S d) (.inl 4) (.inl 5)
    (letters S).omega (letters S).alpha (letters S).beta b

theorem packet_iff (a : Table (Sym Q)) (b : ℕ) (u : List (Mark (combined S d))) :
    acc (choose S d a b) u ↔
      ∃ k z v, u=trace (combined S d) (combined S d).init
        (List.replicate k (.blank,.blank) ++ packet S b z ++ v) ∧ acc d v := by
  rw [choose,filter_exact _ _ _ _ _ _ _ _ (match_omega ..) (match_alpha ..),exact_selected]
  constructor
  · rintro ⟨he,k,z,v,hw,hv⟩
    rw [hw,packet_exact] at he
    exact ⟨k,z,v,he,hv⟩
  · rintro ⟨k,z,v,rfl,hv⟩
    rw [erase]
    exact ⟨rfl,k,z,v,(packet_exact ..).symm,hv⟩

theorem actual_filter (a : Table (Sym Q)) (k b c n : ℕ) (h : b<2*n)
    (v : List (Pair Q)) (hv : acc d v) :
    acc (choose S d a c) (trace (combined S d) (combined S d).init
      (List.replicate k (.blank,.blank) ++ (RawDegree.row (first (seed S b) n)).map pairAt ++ v))
      ↔ c=b := by
  rw [actual_start S k b n h]
  let z := 2*n-b-1
  let T := letters S
  have hf : acc (combined S d) (PortsFront.raw T k b z v) :=
    (exact_front ..).mpr ⟨k,b,z,v,rfl,hv⟩
  rw [choose,filter_exact _ _ _ _ _ _ _ _ (match_omega ..) (match_alpha ..),erase]
  have hh := raw_select T d k b z v
  exact ⟨fun hh' => single_parameter (transient4 T d) T.ha hh'.2.2 hh,
      fun he => he.symm ▸ ⟨rfl,hf,hh⟩⟩

end FixedSource
