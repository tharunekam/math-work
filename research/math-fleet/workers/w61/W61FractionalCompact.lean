import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Clopen

/-! Compactness of probability measures on the space of independent sets. -/

namespace W61FractionalCompact

open MeasureTheory Set Topology
open scoped ENNReal

variable {V : Type*}

/-- Each outcome encodes an independent subset by its Boolean characteristic function. -/
abbrev Sample (G : SimpleGraph V) :=
  {x : V → Bool // ∀ i j, G.Adj i j → ¬ (x i = true ∧ x j = true)}

def event (G : SimpleGraph V) (v : V) : Set (Sample G) := {x | x.val v = true}

theorem event_isClopen (G : SimpleGraph V) (v : V) : IsClopen (event G v) :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply v).comp continuous_subtype_val)

theorem event_measurable [Countable V] (G : SimpleGraph V) (v : V) :
    MeasurableSet (event G v) := (event_isClopen G v).2.measurableSet

private theorem compact_sample (G : SimpleGraph V) : CompactSpace (Sample G) := by
  let good : Set (V → Bool) := {x | ∀ i j, G.Adj i j → ¬ (x i = true ∧ x j = true)}
  have hc : IsClosed good := by
    simp only [good, setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    exact (((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply i)).inter
      ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply j))).isClosed_compl
  exact isCompact_iff_compactSpace.mp hc.isCompact

/-- A finite fractional coloring in probability form. For every finite F, a distribution
on finitely many independent subsets of F covers each vertex with probability at least ε.
For positive ε this is the weighted fractional-cover bound 1/ε: multiply the probabilities
by 1/ε to get cover weights; conversely normalize the weights and add any missing mass at ∅. -/
def FiniteMarginals (G : SimpleGraph V) (ε : ℝ≥0∞) : Prop :=
  ∀ F : Finset V, ∃ n : ℕ, ∃ p : PMF (Fin n), ∃ A : Fin n → Finset V,
    (∀ i, A i ⊆ F) ∧
    (∀ i u, u ∈ A i → ∀ v, v ∈ A i → ¬ G.Adj u v) ∧
    ∀ v ∈ F, ε ≤ p.toMeasure {i | v ∈ A i}

/-- One probability law simultaneously satisfies all the finite fractional marginals. -/
theorem exists_probability [Countable V] (G : SimpleGraph V) (ε : ℝ≥0∞)
    (h : FiniteMarginals G ε) :
    ∃ μ : ProbabilityMeasure (Sample G), ∀ v, ε ≤ (μ : Measure (Sample G)) (event G v) := by
  classical
  let : CompactSpace (Sample G) := compact_sample G
  let C (v : V) : Set (ProbabilityMeasure (Sample G)) :=
    {μ | ε ≤ (μ : Measure (Sample G)) (event G v)}
  have closed (v : V) : IsClosed (C v) := by
    have hc : Continuous (fun μ : ProbabilityMeasure (Sample G) => μ (event G v)) := by
      apply continuous_iff_continuousAt.mpr
      intro μ
      exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id
        (event_isClopen G v)
    have coeContinuous : Continuous ((↑) : ℝ≥0 → ℝ≥0∞) := by fun_prop
    apply isClosed_le continuous_const
    simpa only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      coeContinuous.comp hc
  have finite (F : Finset V) : (⋂ v ∈ F, C v).Nonempty := by
    obtain ⟨n, p, A, _, hA, mass⟩ := h F
    let point (i : Fin n) : Sample G := ⟨fun v => decide (v ∈ A i), by
      intro u v huv hs
      exact hA i u (of_decide_eq_true hs.1) v (of_decide_eq_true hs.2) huv⟩
    let μ : ProbabilityMeasure (Sample G) := ⟨(p.map point).toMeasure, inferInstance⟩
    refine ⟨μ, mem_iInter.mpr (fun v => mem_iInter.mpr (fun hv => ?_))⟩
    change ε ≤ (p.map point).toMeasure (event G v)
    rw [PMF.toMeasure_map_apply point p _ (measurable_of_finite point) (event_measurable G v)]
    simpa [point, event, preimage] using mass v hv
  obtain ⟨μ, hm⟩ := CompactSpace.iInter_nonempty closed finite
  exact ⟨μ, fun v => mem_iInter.mp hm v⟩


end W61FractionalCompact
