import W61FractionalCompact
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Probability.Distributions.Uniform

/-! Finite uniform marginal certificates from ordinary proper colorings. -/

namespace W61FractionalCompact

open MeasureTheory Set
open scoped ENNReal

/-- A uniform choice among the color classes of a proper n-coloring covers
each vertex with probability 1/n, also after restriction to any finite F. -/
theorem finiteMarginals_of_colorable {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (h : G.Colorable n) : FiniteMarginals G (n : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨c⟩ := h
  intro F
  let A (i : Fin n) := F.filter fun v => c v = i
  refine ⟨n, PMF.uniformOfFintype (Fin n), A, ?_, ?_, ?_⟩
  · intro i
    exact Finset.filter_subset _ _
  · intro i u hu v hv huv
    exact c.valid huv ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro v hv
    have he : {i : Fin n | v ∈ A i} = {c v} := by
      ext i
      simp [A, hv, eq_comm]
    rw [he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [PMF.uniformOfFintype_apply]


end W61FractionalCompact
