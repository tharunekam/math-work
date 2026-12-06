import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-! A point selection that is continuous on an open distance tube has a
globally continuous extension agreeing with it on a smaller closed tube.
This uses only the inward collar and the vector-space structure of the target. -/

namespace W863TubeExtension

open scoped Topology
open Filter

/-- At distances at most `δ/3`, the extension agrees exactly with `p`. -/
theorem extend {E F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set E) {δ : ℝ} (hδ : 0 < δ) (p : E → F)
    (hp : ContinuousOn p {x | Metric.infDist x X < δ}) :
    ∃ R : C(E, F), ∀ x, Metric.infDist x X ≤ δ / 3 → R x = p x := by
  let d := fun x : E => Metric.infDist x X
  have hd : Continuous d := Metric.continuous_infDist_pt X
  have third : 0 < δ / 3 := by linarith
  let weight := fun x : E => min 1 (max 0 ((2 * δ / 3 - d x) / (δ / 3)))
  have hw : Continuous weight :=
    continuous_const.min (continuous_const.max ((continuous_const.sub hd).div_const _))
  have inside : IsOpen {z : E | d z < δ} := isOpen_lt hd continuous_const
  have outside : IsOpen {z : E | 2 * δ / 3 < d z} := isOpen_lt continuous_const hd
  refine ⟨⟨fun x => weight x • p x, continuous_iff_continuousAt.mpr ?_⟩, ?_⟩
  · intro x
    by_cases hx : d x < δ
    · exact hw.continuousAt.smul ((hp x hx).continuousAt (inside.mem_nhds hx))
    · have far : δ ≤ d x := le_of_not_gt hx
      have near : ∀ᶠ z in 𝓝 x, 2 * δ / 3 < d z :=
        outside.mem_nhds (show 2 * δ / 3 < d x by linarith)
      apply (continuousAt_const : ContinuousAt (fun _ : E => (0 : F)) x).congr_of_eventuallyEq
      refine near.mono fun z hz => ?_
      have nonpos : (2 * δ / 3 - d z) / (δ / 3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) third.le
      simp only [weight, max_eq_left nonpos, min_eq_right zero_le_one, zero_smul]
  · intro x hx
    have close : d x ≤ δ / 3 := hx
    have unit : 1 ≤ (2 * δ / 3 - d x) / (δ / 3) :=
      (le_div_iff₀ third).mpr (by linarith)
    change weight x • p x = p x
    simp only [weight, max_eq_right (zero_le_one.trans unit), min_eq_left unit, one_smul]

end W863TubeExtension
