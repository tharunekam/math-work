import W390FlagPenalty
import W390RobustStability
import W390RobustTransport

/-! A finite supersaturation and degree-stability bound for tetrahedron-free three-graphs.

The density normalizations use ordered samples with replacement. The proof first
complements the pullback on six slots, so coincident host labels require no
collision estimate.
-/

namespace W390Supersaturation

open W251Limit W251SlotProducts W251ScoreExpectation W390RobustStability

theorem local_bound {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    LocalPenalty G :=
  W390RobustTransport.local_penalty W390FlagPenalty.least_penalty G hG hf

/-- The two loss terms are the rooted degree second moment and a nonnegative flag correction. -/
theorem edge_and_rooted_energy {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    orderedEdgeProbability G + (9 / 5) * rootedEnergy G + correction G / 40 ≤
      5 / 9 + (213 / 40) * orderedDefect G :=
  energy_bound hn G hG (local_bound G hG hf)

theorem ordered_density {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    orderedEdgeProbability G ≤ 5 / 9 + (213 / 40) * orderedDefect G := by
  by_cases hn : 0 < n
  · have energy : 0 ≤ rootedEnergy G :=
      mean_nonneg _ (fun v => sq_nonneg (rootedDensity G v - 5 / 9))
    have corr : 0 ≤ correction G :=
      correction_average_nonneg n (W390RobustAverage.complementBit G)
    linarith only [edge_and_rooted_energy hn G hG hf, energy, corr]
  · have hz : n = 0 := by omega
    subst n
    norm_num [orderedEdgeProbability, orderedDefect]

theorem convex_defect_lower {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    (40 / 213) * (orderedEdgeProbability G - 5 / 9) +
      (24 / 71) * (orderedEdgeProbability G - 5 / 9)^2 ≤ orderedDefect G :=
  convex_density_bound hn G hG (local_bound G hG hf)

/-- Integer form, including hosts with fewer than four vertices. -/
theorem edge_count {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    270 * n * G.card ≤ 25 * n^4 + 5751 * (W390.singleFour G).card := by
  by_cases hn : 0 < n
  · have pos : 0 < (n : ℝ) := by exact_mod_cast hn
    have bound := mul_le_mul_of_nonneg_right (ordered_density G hG hf)
      (show 0 ≤ 45 * (n : ℝ)^4 by positivity)
    have lhs : orderedEdgeProbability G * (45 * (n : ℝ)^4) =
        270 * (n : ℝ) * (G.card : ℝ) := by
      unfold orderedEdgeProbability
      field_simp [pos.ne']
      ring
    have rhs : (5 / 9 + (213 / 40) * orderedDefect G) * (45 * (n : ℝ)^4) =
        25 * (n : ℝ)^4 + 5751 * ((W390.singleFour G).card : ℝ) := by
      unfold orderedDefect
      field_simp [pos.ne']
      ring
    rw [lhs, rhs] at bound
    exact_mod_cast bound
  · have hz : n = 0 := by omega
    subst n
    simp

end W390Supersaturation
