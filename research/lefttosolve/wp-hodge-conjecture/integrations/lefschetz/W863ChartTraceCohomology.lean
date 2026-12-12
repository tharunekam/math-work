import W863ChartTracePeriods
import W863RegisteredPeriodClass

/-! Candidate: ambient-extension independence at the level of the actual
ordinary complex singular cohomology class, not only individual chains. -/
namespace W863ChartTraceCohomology

open OMA.S_wp_hodge_conjecture Set
open W863ChartTracePeriods W863RegisteredPeriodClass

variable {n d k : ℕ} {X : Set (HSpace n)}
  {form other : AmbientForm (HSpace n) (2*k)}

/-- For two registered tests, equal intrinsic chart traces imply equality
of the ordinary complex singular cohomology classes they determine. -/
theorem ofTest_eq_of_chart (hX : SmoothProj n d X)
    (ht : OffDiagonalTest X d k form)
    (htOther : OffDiagonalTest X d k other)
    (h : SameChartTrace X d form other) :
    ofTest hX ht = ofTest hX htOther := by
  obtain ⟨a, _, unique⟩ := existsUnique_on_smooth_cycles hX ht
  have first := unique (ofTest hX ht) (evaluate_chain hX ht)
  have second := unique (ofTest hX htOther) (by
    intro c hx hs hz
    exact (evaluate_chain hX htOther c hx hs hz).trans
      (period_eq_of_chart hX h c hx hs).symm)
  exact first.trans second.symm

end W863ChartTraceCohomology
