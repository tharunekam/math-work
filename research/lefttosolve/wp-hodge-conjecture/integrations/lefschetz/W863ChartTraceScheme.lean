import W863ChartTraceCohomology

/-! Ambient-extension independence transported to ordinary rational periods
and to singular cohomology of the complex points of a realized scheme. -/
namespace W863ChartTraceScheme

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open OMA.S_wp_hodge_conjecture Set
open W863ChartTracePeriods W863RegisteredPeriodClass W863OrdinaryPeriods

variable {n d k : ℕ} {X : Set (HSpace n)}
  {form other : AmbientForm (HSpace n) (2*k)}

/-- The entire rational-homology period functional depends only on the chart trace. -/
theorem ordinaryPeriod_eq_of_chart (hX : SmoothProj n d X)
    (ht : OffDiagonalTest X d k form)
    (htOther : OffDiagonalTest X d k other)
    (h : SameChartTrace X d form other) :
    ordinaryPeriod hX ht = ordinaryPeriod hX htOther := by
  symm
  apply ordinaryPeriod_unique hX ht
  intro c hx hs hz
  exact (ordinaryPeriod_supportedClass hX htOther c hx hs hz).trans
    (period_eq_of_chart hX h c hx hs).symm

/-- Independence also holds on the actual scheme points for a fixed projective
realization. No Hodge filtration or divisor-realization assertion is made. -/
theorem onScheme_eq_of_chart {B : Over (Spec (CommRingCat.of ℂ))}
    (e : ComplexPoint B ≃ₜ X) (hX : SmoothProj n d X)
    (ht : OffDiagonalTest X d k form)
    (htOther : OffDiagonalTest X d k other)
    (h : SameChartTrace X d form other) :
    onScheme e hX ht = onScheme e hX htOther := by
  apply W863DonorPeriods.eq_of_eval_eq (TopCat.of (ComplexPoint B)) (2*k)
  intro v
  rw [onScheme_evaluate, onScheme_evaluate, ordinaryPeriod_eq_of_chart hX ht htOther h]

end W863ChartTraceScheme
