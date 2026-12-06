module
prelude
public import GapReconstruction

@[expose] public section
namespace Erdos41.InfiniteGapInclusion

/-- A strictly positive difference of two sites. -/
def Positive (P : Nat → Prop) (d : Nat) : Prop :=
  0 < d ∧ ∃ a b, P a ∧ P b ∧ a=b+d

def Unbounded (P : Nat → Prop) : Prop := ∀ n, ∃ x, n<x ∧ P x

private theorem shifted {P Q : Nat → Prop}
    (incl : ∀ d, Positive P d → Positive Q d)
    {k x y : Nat} (hk : Q k) (hx : P x) (hy : P y) :
    GapReconstruction.Represents Q (k+x) (k+y) := by
  by_cases eq : x=y
  · exact ⟨k,k,hk,hk,by omega⟩
  by_cases lt : x<y
  · have src : Positive P (y-x) := ⟨by omega,y,x,hy,hx,by omega⟩
    obtain ⟨_,a,b,ha,hb,e⟩ := incl _ src
    exact ⟨b,a,hb,ha,by omega⟩
  · have src : Positive P (x-y) := ⟨by omega,x,y,hx,hy,by omega⟩
    obtain ⟨_,a,b,ha,hb,e⟩ := incl _ src
    exact ⟨a,b,ha,hb,by omega⟩

/-- A single sufficiently high third site selects the ascending alignment
through zero and d, and this alignment then contains every site of P. -/
theorem anchored_subset {P Q : Nat → Prop} (hQ : ListTripleBridge.Unique Q)
    (incl : ∀ d, Positive P d → Positive Q d) {b d t : Nat}
    (zero : P 0) (pd : P d) (pt : P t) (hd : 0<d) (far : b+d<t)
    (qb : Q b) (qbd : Q (b+d)) : ∀ x, P x → Q (b+x) := by
  have toZero (u : Nat) (hu : P u) : GapReconstruction.Represents Q (b+u) b := by
    simpa only [Nat.add_zero] using shifted incl qb hu zero
  have top : Q (b+t) :=
    GapReconstruction.high_two_anchors hQ qb qbd (by omega) (by omega)
      (toZero t pt) (shifted incl qb pt pd)
  intro x hx
  exact GapReconstruction.three_anchors hQ qb qbd top
    (by omega) (by omega) (by omega) (toZero x hx)
    (shifted incl qb hx pd) (shifted incl qb hx pt)

/-- Every unbounded row normalized at zero whose positive gaps occur in a
one-sided ordinary B₃ row is contained in a single translate. The source P
may be an arbitrary predicate. -/
theorem translated_subset {P Q : Nat → Prop} (hQ : ListTripleBridge.Unique Q)
    (zero : P 0) (inf : Unbounded P) (incl : ∀ d, Positive P d → Positive Q d) :
    ∃ b, ∀ x, P x → Q (b+x) := by
  obtain ⟨d,hd,pd⟩ := inf 0
  have src : Positive P d := ⟨hd,d,0,pd,zero,by omega⟩
  obtain ⟨_,a,b,qa,qb,e⟩ := incl d src
  obtain ⟨t,far,pt⟩ := inf (b+d)
  have qbd : Q (b+d) := e ▸ qa
  exact ⟨b,anchored_subset hQ incl zero pd pt hd far qb qbd⟩

/-- Positive differences determine an unbounded normalized one-sided ordinary
B₃ row exactly. -/
theorem normalized_equal {P Q : Nat → Prop}
    (hP : ListTripleBridge.Unique P) (hQ : ListTripleBridge.Unique Q)
    (p0 : P 0) (q0 : Q 0) (pinf : Unbounded P) (qinf : Unbounded Q)
    (same : ∀ d, Positive P d ↔ Positive Q d) : ∀ x, P x ↔ Q x := by
  obtain ⟨b,embedP⟩ := translated_subset hQ p0 pinf (fun d => (same d).mp)
  obtain ⟨c,embedQ⟩ := translated_subset hP q0 qinf (fun d => (same d).mpr)
  have twice (x : Nat) (hx : P x) : P (c+(b+x)) := embedQ _ (embedP _ hx)
  have zero : b+c=0 := by
    by_cases bad : b+c=0
    · exact bad
    · obtain ⟨u,hu,pu⟩ := pinf 0
      have locked := PositiveGapGeometry.gap_unique hP (twice 0 p0) p0
        (twice u pu) pu (by omega) (by omega)
      omega
  have bz : b=0 := by omega
  have cz : c=0 := by omega
  intro x
  constructor
  · intro hx
    simpa only [bz,Nat.zero_add] using embedP x hx
  · intro hx
    simpa only [cz,Nat.zero_add] using embedQ x hx

/-- The first positive vertex decodes the entire normalized row using two
queries to its positive-difference predicate. -/
theorem decode {P : Nat → Prop} (hP : ListTripleBridge.Unique P) {q : Nat}
    (h0 : P 0) (hq : P q) (pos : 0<q) (first : ∀ x, P x → 0<x → q≤x)
    (x : Nat) : P x ↔ x=0 ∨ x=q ∨ (q<x ∧ Positive P x ∧ Positive P (x-q)) := by
  constructor
  · intro hx
    by_cases a : x=0
    · exact Or.inl a
    by_cases b : x=q
    · exact Or.inr (Or.inl b)
    have low := first x hx (by omega)
    exact Or.inr (Or.inr ⟨by omega,⟨by omega,x,0,hx,h0,by omega⟩,
      ⟨by omega,x,q,hx,hq,by omega⟩⟩)
  · rintro (rfl | rfl | ⟨far,px,dx⟩)
    · exact h0
    · exact hq
    · obtain ⟨_,a,b,ha,hb,hab⟩ := px
      obtain ⟨_,c,d,hc,hd,hcd⟩ := dx
      exact GapReconstruction.high_two_anchors hP h0 hq (by omega) (by omega)
        ⟨a,b,ha,hb,by omega⟩ ⟨c,d,hc,hd,by omega⟩

end Erdos41.InfiniteGapInclusion
#print axioms Erdos41.InfiniteGapInclusion.anchored_subset
#print axioms Erdos41.InfiniteGapInclusion.translated_subset
#print axioms Erdos41.InfiniteGapInclusion.normalized_equal
#print axioms Erdos41.InfiniteGapInclusion.decode
