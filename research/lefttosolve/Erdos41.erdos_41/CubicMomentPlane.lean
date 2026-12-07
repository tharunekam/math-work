module
prelude
public import Init.Grind

@[expose] public section
namespace Erdos41.CubicMomentPlane
open Lean Grind

private theorem pair_square {K : Type} [CommRing K] (a b : K) :
    a^2+b^2=(a+b)^2-2*(a*b) := by grind only

private theorem pair_cube {K : Type} [CommRing K] (a b : K) :
    a^3+b^3=(a+b)^3-3*(a+b)*(a*b) := by grind only

/-- The cleared-denominator decoder is valid over any commutative ring. -/
theorem comparison {K : Type} [CommRing K] (a b c e S r q P Q : K)
    (asum : a+b=S) (aprod : a*b=P) (csum : c+e=S-r) (cprod : c*e=Q)
    (difference : 2*(P-Q)=2*r*S-r^2-q)
    (negativeProduct : 6*r*Q=2*r^3+3*S*(q-r^2)) :
    (a+b)-(c+e)=r ∧ (a^2+b^2)-(c^2+e^2)=q ∧
      2*((a^3+b^3)-(c^3+e^3))=0 := by
  constructor
  · rw [asum,csum]
    grind only
  constructor
  · rw [pair_square a b,pair_square c e,asum,aprod,csum,cprod]
    calc
      (S^2-2*P)-((S-r)^2-2*Q) =
          q + ((2*r*S-r^2-q)-2*(P-Q)) := by grind only
      _ = q := by rw [difference]; grind only
  · rw [pair_cube a b,pair_cube c e,asum,aprod,csum,cprod]
    calc
      2*((S^3-3*S*P)-((S-r)^3-3*(S-r)*Q)) =
          (2*r^3+3*S*(q-r^2)-6*r*Q) +
          3*S*((2*r*S-r^2-q)-2*(P-Q)) := by grind only
      _ = 0 := by rw [negativeProduct,difference]; grind only

theorem antipodal {K : Type} [CommRing K] (a b q : K)
    (difference : 2*(a^2-b^2)=q) :
    (a+(-a))-(b+(-b))=0 ∧ (a^2+(-a)^2)-(b^2+(-b)^2)=q ∧
      (a^3+(-a)^3)-(b^3+(-b)^3)=0 := by
  constructor
  · grind only
  constructor
  · calc
      (a^2+(-a)^2)-(b^2+(-b)^2)=2*(a^2-b^2) := by grind only
      _ = q := difference
  · grind only

end Erdos41.CubicMomentPlane
#print axioms Erdos41.CubicMomentPlane.comparison
#print axioms Erdos41.CubicMomentPlane.antipodal
