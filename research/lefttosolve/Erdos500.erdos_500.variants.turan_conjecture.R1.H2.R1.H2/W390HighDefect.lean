import W390FiveParity
import W390FourMoments
import W390DefectExpectation

/-! High densities of one-edge quartets force a smaller edge density. -/

namespace W390HighDefect

open W251Density W251Limit W251Sampling W251SlotProducts W251LocalEnergy
open W390Clone W390FourMoments

/-- On four slots, four present triples would be a tetrahedron. -/
theorem four_pull_le_three {n : ℕ} (s : Fin 4 → Fin n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    (pull s G).card ≤ 3 := by
  let U : Finset (Fin 4) := Finset.univ
  have hc : U.card = 4 := by simp [U]
  have hp : (U.powersetCard 3).card = 4 := by
    simpa only [Finset.card_powersetCard, hc] using (show (4 : ℕ).choose 3 = 4 by decide)
  have sub : pull s G ⊆ U.powersetCard 3 := pull_uniform s G
  by_contra! h
  have eq : pull s G = U.powersetCard 3 :=
    Finset.eq_of_subset_of_card_le sub (by omega)
  exact W390BlowupCounts.free_pull s G hG hf ⟨U, hc, eq.ge⟩

private theorem quartet_identity (k : ℕ) (h : k ≤ 3) :
    (3 * (if k % 2 = 0 then 1 else 0) + 4 * (if k = 1 then 1 else 0 : ℝ)) +
      2 * (k.choose 2 : ℝ) = 3 + (k : ℝ) := by
  interval_cases k <;> norm_num [Nat.choose]

/-- Keep the second moment of the pair codegrees in the high-defect bound. -/
theorem pair_energy {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4 + 3 * codegreeSquare G ≤
      orderedEdgeProbability G + 3 / 5 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let k := fun s : Fin 4 → Fin n => (pull s G).card
  let parity := fun s => if k s % 2 = 0 then (1 : ℝ) else 0
  let single := fun s => if k s = 1 then (1 : ℝ) else 0
  let edges := fun s => (k s : ℝ)
  let pairs := fun s => ((k s).choose 2 : ℝ)
  have pointwise : (fun s => (3 * parity s + 4 * single s) + 2 * pairs s) =
      (fun s => 3 + edges s) := by
    funext s
    exact quartet_identity _ (four_pull_le_three s G hG hf)
  have totals := congrArg mean pointwise
  rw [mean_add, mean_add, mean_scale, mean_scale, mean_scale, mean_add, mean_const] at totals
  have he : mean edges = 4 * orderedEdgeProbability G := by
    simpa only [extensionAverage_eq_mean] using mean_face_count hn G hG
  have hp : mean pairs = 6 * codegreeSquare G := by
    simpa only [extensionAverage_eq_mean] using mean_face_pairs G
  have hs : mean single = 24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4 := by
    simpa only [extensionAverage_eq_mean] using W390DefectExpectation.four_slot_single_mean G hG
  have low : (1 / 5 : ℝ) ≤ mean parity := by
    simpa only [extensionAverage_eq_mean] using W390FiveParity.mean_even hn G
  rw [he, hp, hs] at totals
  linarith only [low, totals]

/-- A positive fraction above five ninths requires a strictly bounded one-edge density. -/
theorem defect_upper {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4 ≤
      3 / 5 + orderedEdgeProbability G - 3 * (orderedEdgeProbability G)^2 := by
  linarith only [pair_energy hn G hG hf, codegree_square_ge hn G hG]

theorem upper_five_ninths_of_large_defect {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4)
    (large : 31 / 135 ≤ 24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4) :
    orderedEdgeProbability G ≤ 5 / 9 := by
  by_contra! above
  nlinarith only [large, above, defect_upper hn G hG hf, sq_nonneg (orderedEdgeProbability G - 5 / 9)]

end W390HighDefect
