import FourLineStrips
import OMAReductions.R_Erdos101_erdos_101_R22

/-! The registered R22.H2 is equivalent to a uniform estimate for the separated
four-point lines, restricted to projections with the prescribed strip occupancy. -/
namespace FourPointLines.StripCuts
open EuclideanGeometry
open scoped Classical

/-- Uniform strip sparsity, on the same five-free configurations and incidence
hypotheses as the registered R22.H2. Only cuts with the specified occupancy
are tested. -/
def separatedStripSparsity : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ S : Finset StripPlane, N ≤ S.card →
    NonCollinearFor 5 (S : Set StripPlane) →
    2 * (linesWithPointsFor 2 (S : Set StripPlane)).ncard +
      6 * (linesWithPointsFor 3 (S : Set StripPlane)).ncard +
      12 * (linesWithPointsFor 4 (S : Set StripPlane)).ncard = S.card * (S.card - 1) →
    3 + (linesWithPointsFor 4 (S : Set StripPlane)).ncard ≤
      (linesWithPointsFor 2 (S : Set StripPlane)).ncard →
    ∀ c s t v : ℝ, Set.InjOn (abscissa c) (S : Set StripPlane) → s < t → t < v →
      (S.filter (fun x => s < abscissa c x ∧ abscissa c x < t)).card =
        2 * (linesWithPointsFor 4 (S : Set StripPlane)).ncard / (3 * (S.card - 1)) + 1 →
      ((stripFourLines S c s t v).card : ℝ) < η * (S.card : ℝ) ^ 2

theorem separated_iff_registered :
    separatedStripSparsity ↔ OMA.R_Erdos101_erdos_101_R22.H2 := by
  constructor
  · intro h ε hε _hεmax
    let η : ℝ := (4 / 27) * ε ^ 3
    have hη : 0 < η := mul_pos (by norm_num) (pow_pos hε 3)
    obtain ⟨N,hN⟩ := h η hη
    refine ⟨max N 2, ?_⟩
    intro S hn h5 hp ho
    by_contra! hd
    obtain ⟨c,s,t,v,hi,hst,htv,hw,hl⟩ :=
      canonical_density_strips S hε (le_trans (le_max_right N 2) hn) hd
    exact (not_lt_of_ge hl) (hN S (le_trans (le_max_left N 2) hn) h5 hp ho c s t v hi hst htv hw)
  · intro h η hη
    let ε := min η (1 / 28 : ℝ)
    have hε : 0 < ε := lt_min hη (by norm_num)
    have hεmax : ε < 1 / 14 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨N,hN⟩ := h ε hε hεmax
    refine ⟨N, ?_⟩
    intro S hn h5 hp ho c s t v _hi _hst _htv _hw
    have hs : (stripFourLines S c s t v).card ≤ (linesWithPointsFor 4 (S : Set StripPlane)).ncard := by
      rw [canonical_fourLines_card]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hs' : ((stripFourLines S c s t v).card : ℝ) ≤ ((linesWithPointsFor 4 (S : Set StripPlane)).ncard : ℝ) := by
      exact_mod_cast hs
    exact lt_of_le_of_lt hs' (lt_of_lt_of_le (hN S hn h5 hp ho)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))

end FourPointLines.StripCuts
