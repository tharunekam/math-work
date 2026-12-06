import W390SevenCoordinates
import W390SevenExtension
import W390SevenNegative
import W390SixCharts
import W390HighDefect
import W390SubsetMarginal

/-! A seven-vertex quartet inequality and its consequences for ordered densities. -/

namespace W390SevenDensity

open W390WeightedQuartets W390SevenStats W390SevenCoordinates W390SixCharts
open W390Clone W390FourMoments W251Encode W251Complement W251Sampling
open W251LocalEnergy W251SlotProducts W251Limit

/-- Nonnegative histogram weight for every tetrahedron-free seven-vertex host. -/
theorem seven_nonneg (H : Finset (Finset (Fin 7))) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) : 0 ≤ all weight H := by
  by_contra! neg
  obtain ⟨π, bad, least⟩ := negative_least_deletion weight H hH neg
  let Y := pull π H
  let X := base Y
  have hy : Y ⊆ Finset.univ.powersetCard 3 := pull_uniform π H
  have fy : ¬ Y.ContainsCompleteHypergraph 3 4 := W390BlowupCounts.free_pull π H hH hf
  have hx : X ⊆ Finset.univ.powersetCard 3 :=
    pull_uniform (Fin.castSucc : Fin 6 → Fin 7) Y
  have fx : ¬ X.ContainsCompleteHypergraph 3 4 :=
    W390BlowupCounts.free_pull (Fin.castSucc : Fin 6 → Fin 7) Y hy fy
  have nonempty : W390FlagPenalty.nonemptyQuads (baseMask Y) = true :=
    W390EncodedQuartets.nonempty_complement X fx
  have badMask : sixWeight (baseMask Y) < 0 := by
    change sixWeight (encode (complement X)) < 0
    rw [← six_weight X hx]
    exact bad
  have selected := least_negative (encode_lt (complement X)) nonempty least badMask
  have good := extension_nonneg selected (linkMask_lt Y) (eligible Y hy fy)
  change 0 ≤ sevenWeight (baseMask Y) (linkMask Y) at good
  rw [← seven_weight Y hy] at good
  have preserved : all weight Y = all weight H := all_perm weight H hH π
  omega

private theorem identity_at (k : ℕ) (hk : k ≤ 3) :
    3 * (weight k : ℝ) =
      ((12 + 25 * (k : ℝ)) - 40 * (if k = 1 then 1 else 0)) -
        32 * (k.choose 2 : ℝ) := by
  interval_cases k <;> norm_num [weight, Nat.choose]

/-- The seven-slot support retains the pair codegree second moment. -/
theorem pair_density {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4 + (24 / 5) * codegreeSquare G ≤
      3 / 10 + (5 / 2) * orderedEdgeProbability G := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let k := fun s : Fin 4 → Fin n => (pull s G).card
  let val := fun s => (weight (k s) : ℝ)
  let one := fun s => if k s = 1 then (1 : ℝ) else 0
  let ed := fun s => (k s : ℝ)
  let pp := fun s => ((k s).choose 2 : ℝ)
  have nonneg : 0 ≤ extensionAverage 7 n (fun s =>
      ∑ Q ∈ (Finset.univ : Finset (Fin 7)).powersetCard 4,
        (weight (((pull s G).hypergraphInduce Q).card) : ℝ)) := by
    unfold extensionAverage
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro s _
    have ht := seven_nonneg (pull s G) (pull_uniform s G) (W390BlowupCounts.free_pull s G hG hf)
    unfold all onSet at ht
    exact_mod_cast ht
  have histogram := W390SubsetMarginal.mean_histogram hn G 7 4 (fun j => (weight j : ℝ))
  rw [histogram, show ((7 : ℕ).choose 4 : ℝ) = 35 by norm_num [Nat.choose],
    extensionAverage_eq_mean] at nonneg
  change 0 ≤ (35 : ℝ) * mean val at nonneg
  have meanWeight : 0 ≤ mean val := by linarith only [nonneg]
  have pointwise : (fun s => 3 * val s) =
      (fun s => ((12 + 25 * ed s) - 40 * one s) - 32 * pp s) := by
    funext s
    exact identity_at _ (W390HighDefect.four_pull_le_three s G hG hf)
  have eq := congrArg mean pointwise
  rw [mean_scale, mean_sub, mean_sub, mean_add, mean_const,
    mean_scale, mean_scale, mean_scale] at eq
  have h1 : mean one = 24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4 := by
    simpa only [extensionAverage_eq_mean] using W390DefectExpectation.four_slot_single_mean G hG
  have h2 : mean ed = 4 * orderedEdgeProbability G := by
    simpa only [extensionAverage_eq_mean] using mean_face_count hn G hG
  have h3 : mean pp = 6 * codegreeSquare G := by
    simpa only [extensionAverage_eq_mean] using mean_face_pairs G
  rw [h1, h2, h3] at eq
  linarith only [eq, meanWeight]

theorem high_defect_bound {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4 ≤ 3 / 10 +
      (5 / 2) * orderedEdgeProbability G - (24 / 5) * (orderedEdgeProbability G)^2 := by
  linarith only [pair_density hn G hG hf, codegree_square_ge hn G hG]

theorem five_ninths_of_large_defect {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4)
    (h : 28 / 135 ≤ 24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4) :
    orderedEdgeProbability G ≤ 5 / 9 := by
  by_contra! above
  nlinarith only [h, above, high_defect_bound hn G hG hf, sq_nonneg (orderedEdgeProbability G - 5 / 9)]

end W390SevenDensity
