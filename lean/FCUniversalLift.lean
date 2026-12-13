import FCDisplay
import FCBinary

namespace FCUniversalLift
open Machines FixedBlocks FCSwitch FCDisplay FCBinary SerializedReductions
open AutoGraphs FCGirth

abbrev Letter (A : Type) := Option (FCSlotDFA.Cell A)
variable {A C S : Type} [DecidableEq S]
variable {D : FCRawSwitch.Source A} {L : Library}
structure Spec (e : A → Bool) (P : FCRawSwitch.Presentation D L) (T : FCMark.Track e P)
    (a : Table (Letter A)) (f : PrimDFA.Family C (Letter A) S) (d : DFA (Letter A × Letter A)) (p : C) : Prop where
  domain : ∀ x, acc (PrimDFA.castFamily f p) x ↔ FCWordDFA.IsVertex D e x
  relation : ∀ x y, FCWordDFA.IsVertex D e x → FCWordDFA.IsVertex D e y →
    (sameLengthEdge d x y ↔ FCWordDFA.IsEdge D e x y)

variable {e : A → Bool} {P : FCRawSwitch.Presentation D L} {T : FCMark.Track e P}
    {a : Table (Letter A)} {f : PrimDFA.Family C (Letter A) S}
    {d : DFA (Letter A × Letter A)} {p : C} (H : Spec e P T a f d p)

abbrev Vert (g : GraphImage) := {x : List Bool // acc (vertex g) x}
def Adj (g : GraphImage) (x y : Vert g) := acc (edge g) (zipPad x.val y.val)
def send (a : Table (Letter A)) (T : FCMark.Track e P) (x : Point L) :=
  encode (binaryCode a) (display e P T x)

include H
theorem cover (w : List Bool) :
    acc (vertex (image a f d p)) w ↔ ∃ x, send a T x = w := by
  rw [word_exact]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,rfl⟩ := (listed e P T y).mp ((H.domain _).mp hy)
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(H.domain _).mpr (shown e P T x),rfl⟩

theorem pair (x y : Point L) :
    acc (edge (image a f d p)) (zipPad (send a T x) (send a T y)) ↔ Full L x y :=
  (pair_exact ..).trans ((H.relation _ _ (shown e P T x) (shown e P T y)).trans (edges e P T x y))

noncomputable def name (H : Spec e P T a f d p) (x : Point L) : Vert (image a f d p) :=
  ⟨send a T x,(cover H _).mpr ⟨x,rfl⟩⟩

theorem bij : Function.Bijective (name H) := by
  constructor
  · intro x y h
    exact unique e P T (encode_injective _ _ _ (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx⟩ := (cover H y.val).mp y.property
    exact ⟨x,Subtype.ext hx⟩

noncomputable def iso (H : Spec e P T a f d p) := Equiv.ofBijective (name H) (bij H)

theorem reflect (x y : Vert (image a f d p)) :
    Full L ((iso H).symm x) ((iso H).symm y) ↔ Adj (image a f d p) x y := by
  have hh : Adj (image a f d p) (iso H ((iso H).symm x)) (iso H ((iso H).symm y)) ↔
      Full L ((iso H).symm x) ((iso H).symm y) := pair H _ _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
  exact hh.symm

omit [DecidableEq S] H in
theorem length (x y : List Bool) (h : acc (edge (image a f d p)) (zipPad x y)) :
    x.length = y.length := ((NoPadding.padded_accept _ x y).mp ((edge_exact ..).mp h)).1

theorem chromatic (q : ℕ) (hq : 0 < q) :
    (∃ c : List Bool → Fin q, properColor (vertex (image a f d p)) (edge (image a f d p)) c) ↔
      Nonempty (Coloring (Full L) q) := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨⟨fun x => c (send a T x),fun x y h =>
      hc _ _ (name H x).property (name H y).property ((pair H x y).mpr h)⟩⟩
  · rintro ⟨c⟩
    refine ⟨fun x => if h : acc (vertex (image a f d p)) x then c.val ((iso H).symm ⟨x,h⟩)
      else ⟨0,hq⟩,?_⟩
    intro x y hx hy h
    simp only [dif_pos hx,dif_pos hy]
    exact c.property ((reflect H ⟨x,hx⟩ ⟨y,hy⟩).mpr h)

theorem natFC : NatCodec.natFC (number a f d p) ↔ ∃ q, Nonempty (Coloring (Full L) q) := by
  simp only [NatCodec.natFC,parse,Option.some.injEq,exists_eq_left',finiteColor]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1,(chromatic H (k+1) (Nat.succ_pos _)).mp hk⟩
  · rintro ⟨k,⟨c⟩⟩
    refine ⟨k,(chromatic H (k+1) (Nat.succ_pos _)).mpr ⟨⟨fun x => (c.val x).castSucc,?_⟩⟩⟩
    intro x y h he
    have hv := congrArg Fin.val he; exact c.property h (Fin.ext hv)

theorem girth {g : ℕ} (safe : Safe (Full L) g) : Safe (Adj (image a f d p)) g := by
  intro n x h ho
  exact safe n _ (mapWalk (iso H).symm (fun _ _ hh => (reflect H _ _).mpr hh) h) ho

theorem clique (k : ℕ) :
    HasClique (Adj (image a f d p)) k ↔ HasClique (Full L) k := by
  constructor
  · rintro ⟨w,hi,he⟩
    exact ⟨(iso H).symm ∘ w,(iso H).symm.injective.comp hi,
      fun i j hij => (reflect H _ _).mpr (he i j hij)⟩
  · rintro ⟨w,hi,he⟩
    exact ⟨(iso H) ∘ w,(iso H).injective.comp hi,
      fun i j hij => (pair H _ _).mpr (he i j hij)⟩

#print axioms natFC
#print axioms chromatic
#print axioms clique
#print axioms girth
end FCUniversalLift
