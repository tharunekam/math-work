module
prelude
public import MomentCurveTripleFibers

@[expose] public section
namespace Erdos41.QuarticPairedMoments
open Lean.Grind

variable {K : Type} [Field K]

theorem fourth_identity (a b c : K) :
    8*(a+b+c)*(a^3+b^3+c^3)=
      6*(a^4+b^4+c^4)-(a+b+c)^4+6*(a+b+c)^2*(a^2+b^2+c^2)-3*(a^2+b^2+c^2)^2 := by
  grind only

private theorem eight_ne_zero (h2 : (2:K)≠0) : (8:K)≠0 := by
  intro h8
  have prod : (2:K)*(2*2)=0 := by grind only
  have pair := (Field.of_mul_eq_zero prod).resolve_left h2
  exact (Field.of_mul_eq_zero pair).elim h2 h2

/-- On nonzero-sum triples the first, second, and fourth moments suffice. -/
theorem permutation (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    {a b c u v w : K} (nonzero : a+b+c≠0)
    (one : a+b+c=u+v+w)
    (two : a^2+b^2+c^2=u^2+v^2+w^2)
    (four : a^4+b^4+c^4=u^4+v^4+w^4) : [a,b,c].Perm [u,v,w] := by
  have left := fourth_identity a b c
  have right := fourth_identity u v w
  rw [←one,←two,←four] at right
  have common : (8:K)*(a+b+c)≠0 := fun h =>
    (Field.of_mul_eq_zero h).elim (eight_ne_zero h2) nonzero
  have product : (8:K)*(a+b+c)*((a^3+b^3+c^3)-(u^3+v^3+w^3))=0 := by
    have same := left.trans right.symm
    grind only
  have diff := (Field.of_mul_eq_zero product).resolve_left common
  exact MomentCurveTripleFibers.power_sum_permutation h2 h3 one two (by grind only)

/-- Opposite parameters keep both low coordinates. -/
theorem opposite (x : K) : (-x)^2=x^2 ∧ (-x)^4=x^4 := by
  constructor <;> grind only

end Erdos41.QuarticPairedMoments
#print axioms Erdos41.QuarticPairedMoments.fourth_identity
#print axioms Erdos41.QuarticPairedMoments.permutation
#print axioms Erdos41.QuarticPairedMoments.opposite

