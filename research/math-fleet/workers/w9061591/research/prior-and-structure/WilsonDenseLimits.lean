import Mathlib

namespace W9061591.WilsonLimits
open Filter Metric Set
open scoped Topology

theorem extend_from_dense {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    (v : ℕ → X → Y) (L : ℝ) (hL : 0 ≤ L)
    (lip : ∀ n x y, dist (v n x) (v n y) ≤ L*dist x y)
    {D : Set X} (dense : Dense D) (conv : ∀ y ∈ D, ∃ a, Tendsto (fun n => v n y) atTop (𝓝 a))
    (x : X) : ∃ a, Tendsto (fun n => v n x) atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have den : 0 < 4*(L+1) := by linarith
  have hp : 0 < ε/(4*(L+1)) := div_pos he den
  obtain ⟨y,hy,close⟩ := Metric.mem_closure_iff.mp (dense x) _ hp
  have hdist : L*dist x y < ε/4 := by
    have h := (lt_div_iff₀ den).mp close
    nlinarith only [h,dist_nonneg (x := x) (y := y)]
  obtain ⟨a,limit⟩ := conv y hy
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp limit.cauchySeq (ε/2) (half_pos he)
  refine ⟨N,?_⟩
  intro i hi j hj
  calc
    dist (v i x) (v j x) ≤ dist (v i x) (v i y) + (dist (v i y) (v j y) + dist (v j y) (v j x)) :=
      (dist_triangle (v i x) (v i y) (v j x)).trans
        (add_le_add_right (dist_triangle (v i y) (v j y) (v j x)) _)
    _ < ε := by
      have h1 := (lip i x y).trans_lt hdist
      have h2 := (lip j x y).trans_lt hdist
      rw [dist_comm (v j y) (v j x)]
      linarith only [h1,h2,hN i hi j hj]

theorem limit_lipschitz {X : Type*} [PseudoMetricSpace X] (v : ℕ → X → ℂ) (L : ℝ)
    (lip : ∀ n x y, dist (v n x) (v n y) ≤ L*dist x y) (f : X → ℂ)
    (lim : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x))) (x y : X) :
    dist (f x) (f y) ≤ L*dist x y :=
  le_of_tendsto_of_tendsto' ((lim x).dist (lim y)) tendsto_const_nhds (fun n => lip n x y)

end W9061591.WilsonLimits
