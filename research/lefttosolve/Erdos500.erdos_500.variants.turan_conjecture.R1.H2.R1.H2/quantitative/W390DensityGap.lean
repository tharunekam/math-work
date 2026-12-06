import W390AcceptedRestricted
import W390ExplicitRemoval

/-! Consequences of the two sibling theorems for the rare-one-edge regime. -/

namespace W390DensityGap

open W251Complement W251Limit

/-- Explicit finite error in the stock-accepted restricted five-ninths inequality. -/
theorem restricted_finite {n : ℕ} (hn : 6 ≤ n) (H : Finset (Finset (Fin n)))
    (uniform : H ⊆ Finset.univ.powersetCard 3) (free : ¬ H.ContainsCompleteHypergraph 3 4)
    (single : ∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) :
    (H.card : ℝ) ≤ (5 / 9 + (1239 / 4) / (n : ℝ)) * (n.choose 3 : ℝ) := by
  have lb := W251Density.finite_lower_of_certificate W251Canonical.certificate_nonnegative
    n hn (complement H) (complement_subset H) ((forbidden_iff uniform).mp ⟨free, single⟩)
  have pos : (0 : ℝ) < (n.choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)
  have diff : 4 / 9 - (1239 / 4) / (n : ℝ) ≤
      ((complement H).card : ℝ) / (n.choose 3 : ℝ) := by
    unfold edgeDensity at lb
    linarith only [lb]
  have mass : ((complement H).card : ℝ) + (H.card : ℝ) = (n.choose 3 : ℝ) := by
    exact_mod_cast (show (complement H).card + H.card = n.choose 3 by
      simpa only [Fintype.card_fin] using card_complement_add_card uniform)
  nlinarith only [(le_div_iff₀ pos).mp diff, mass]

/-- Any clean repair incurs at least the excess of the edge count above the
finite restricted bound in deleted triples alone. -/
theorem deleted_mass {n : ℕ} (hn : 6 ≤ n) (G H : Finset (Finset (Fin n)))
    (uniform : H ⊆ Finset.univ.powersetCard 3) (free : ¬ H.ContainsCompleteHypergraph 3 4)
    (single : ∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) :
    (G.card : ℝ) - (5 / 9 + (1239 / 4) / (n : ℝ)) * (n.choose 3 : ℝ) ≤
      ((G \ H).card : ℝ) := by
  have card : (G.card : ℝ) ≤ ((G \ H).card : ℝ) + (H.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := G) (t := H))
  linarith only [card, restricted_finite hn H uniform free single]

/-- If the one-edge density is below the explicit H2 threshold, its repair
tolerance adds directly to the finite H1 edge-density bound. -/
theorem finite_transfer {n : ℕ} (hn : 6 ≤ n) (η : ℝ) (hη : 0 < η)
    (G : Finset (Finset (Fin n))) (uniform : G ⊆ Finset.univ.powersetCard 3)
    (free : ¬ G.ContainsCompleteHypergraph 3 4)
    (small : ((W390.singleFour G).card : ℝ) ≤
      W390ExplicitRemoval.allOrdersDensity (min η 1) * (n.choose 4 : ℝ)) :
    (G.card : ℝ) ≤ (5 / 9 + (1239 / 4) / (n : ℝ) + η) * (n.choose 3 : ℝ) := by
  obtain ⟨_, repair⟩ := W390ExplicitRemoval.all_positive_tolerances η hη
  obtain ⟨H, hH, hf, hs, edits⟩ := repair n G uniform free small
  have inserted : 0 ≤ ((H \ G).card : ℝ) := by positivity
  nlinarith only [deleted_mass hn G H hH hf hs, edits, inserted]

/-- Explicit supersaturation for every sufficiently large finite host. -/
theorem dense_forces_single {n : ℕ} (hn : 6 ≤ n) (ε : ℝ) (hε : 0 < ε)
    (scale : 1239 ≤ 2 * ε * (n : ℝ)) (G : Finset (Finset (Fin n)))
    (uniform : G ⊆ Finset.univ.powersetCard 3) (free : ¬ G.ContainsCompleteHypergraph 3 4)
    (dense : (5 / 9 + ε) * (n.choose 3 : ℝ) < (G.card : ℝ)) :
    W390ExplicitRemoval.allOrdersDensity (min (ε / 2) 1) * (n.choose 4 : ℝ) <
      ((W390.singleFour G).card : ℝ) := by
  by_contra! small
  have bound := finite_transfer hn (ε / 2) (half_pos hε) G uniform free small
  have npos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have loss : (1239 / 4 : ℝ) / (n : ℝ) ≤ ε / 2 :=
    (div_le_iff₀ npos).mpr (by nlinarith only [scale])
  have scalar : 5 / 9 + (1239 / 4 : ℝ) / (n : ℝ) + ε / 2 ≤ 5 / 9 + ε := by
    linarith only [loss]
  exact (not_lt_of_ge (bound.trans (mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg _)))) dense

end W390DensityGap
