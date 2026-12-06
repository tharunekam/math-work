module
prelude
public import PositiveGapGeometry
public import Init.ByCases

@[expose] public section
namespace Erdos41.GapReconstruction

/-- The signed gap x−p occurs in the row. The sum equation avoids truncated
subtraction on natural coordinates and works in either orientation. -/
def Represents (P : Nat → Prop) (x p : Nat) : Prop :=
  ∃ a b, P a ∧ P b ∧ x+b=p+a

/-- A pair of anchors determines the candidate up to reflection through their
midpoint. -/
theorem two_anchors {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {x p q : Nat} (hp : P p) (hq : P q) (hpq : p≠q)
    (rxp : Represents P x p) (rxq : Represents P x q) :
    P x ∨ ∃ z, P z ∧ x+z=p+q := by
  by_cases xp : x=p
  · exact Or.inl (xp.symm ▸ hp)
  by_cases xq : x=q
  · exact Or.inl (xq.symm ▸ hq)
  obtain ⟨a,b,ha,hb,hab⟩ := rxp
  obtain ⟨c,d,hc,hd,hcd⟩ := rxq
  have old := PositiveGapGeometry.old_adjacent hP ha hb hc hd hp hq
    (by omega) (by omega) hpq (by omega)
  rcases old with same | same
  · have pin := PositiveGapGeometry.gap_unique hP hp hq hb hd hpq (by omega)
    have eq : x=a := by omega
    exact Or.inl (eq.symm ▸ ha)
  · have pin := PositiveGapGeometry.gap_unique hP hp hq hc ha hpq (by omega)
    exact Or.inr ⟨b,hb,by omega⟩

/-- On a one-sided row, two anchors identify every sufficiently high site. -/
theorem high_two_anchors {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {x p q : Nat} (hp : P p) (hq : P q) (hpq : p≠q) (high : p+q<x)
    (rxp : Represents P x p) (rxq : Represents P x q) : P x := by
  rcases two_anchors hP hp hq hpq rxp rxq with yes | ⟨z,_,hz⟩
  · exact yes
  · omega

/-- An outside vertex has old signed gaps to at most two sites of the row. -/
theorem three_anchors {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {x p q r : Nat} (hp : P p) (hq : P q) (hr : P r)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r)
    (rxp : Represents P x p) (rxq : Represents P x q)
    (rxr : Represents P x r) : P x := by
  by_cases hx : P x
  · exact hx
  obtain ⟨u,hu,heu⟩ := (two_anchors hP hp hq hpq rxp rxq).resolve_left hx
  obtain ⟨v,hv,hev⟩ := (two_anchors hP hp hr hpr rxp rxr).resolve_left hx
  have pin := PositiveGapGeometry.gap_unique hP hq hr hu hv hqr (by omega)
  have eq : x=p := by omega
  exact eq.symm ▸ hp

end Erdos41.GapReconstruction
#print axioms Erdos41.GapReconstruction.two_anchors
#print axioms Erdos41.GapReconstruction.high_two_anchors
#print axioms Erdos41.GapReconstruction.three_anchors
