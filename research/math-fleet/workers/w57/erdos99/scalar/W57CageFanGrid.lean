import Mathlib

namespace W57.CageFanGrid

-- Arithmetic of discarding at most (2k+1) block-size units per row.
theorem block_survival (E k B R : ℝ)
    (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hfloor : 4 * k * B ≤ E)
    (hloss : E ≤ R + (2 * k + 1) * B) :
    E ≤ 4 * R := by
  have h := mul_nonneg (sub_nonneg.mpr hk) hB
  nlinarith

-- Finite weighted pigeonhole: w is the size of each full block,
-- c the number of complete rows containing that block.
theorem weighted_pigeonhole {ι : Type*} [Fintype ι] [Nonempty ι]
    (w c : ι → ℝ) (E m : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hm : ∑ i, w i ≤ m)
    (hE : E ≤ 4 * ∑ i, w i * c i) :
    ∃ i, E ≤ 4 * m * c i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι) c Finset.univ_nonempty
  have hs : (∑ j, w j * c j) ≤ (∑ j, w j) * c i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hw j))
  have hh := mul_le_mul_of_nonneg_right hm (hc i)
  refine ⟨i, ?_⟩
  calc
    E ≤ 4 * ∑ j, w j * c j := hE
    _ ≤ 4 * ((∑ j, w j) * c i) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ 4 * m * c i := by nlinarith

-- Quadratic crossing mass and linear track budget imply linear grid size.
theorem grid_row_lower (E c D m t C : ℝ)
    (hD : 0 < D) (ht : 0 ≤ t)
    (hE : c * D^2 ≤ E) (hcount : E ≤ 4 * m * t)
    (hm : m ≤ C * D) :
    c * D ≤ 4 * C * t := by
  have h := mul_le_mul_of_nonneg_right hm ht
  by_contra! hn
  have hp := mul_pos hD (sub_pos.mpr hn)
  nlinarith

-- Fan-side advance is at least half the crossing count times sqrt(3),
-- even after discarding half the complementary tracks.
theorem support_depth (t kept gap : ℝ)
    (hkeep : t ≤ 2 * kept)
    (hgap : Real.sqrt 3 / 2 * kept ≤ gap) :
    Real.sqrt 3 / 4 * t ≤ gap := by
  have h := mul_le_mul_of_nonneg_left hkeep (Real.sqrt_nonneg 3)
  linarith

-- Removing tracks incident to other cages costs at most their crossing budget.
theorem remaining_crossings (E kept lost c D P : ℝ)
    (hE : c * D^2 ≤ E) (hcount : E ≤ kept + lost)
    (hloss : lost ≤ 2 / Real.sqrt 3 * D * P) :
    c * D^2 - 2 / Real.sqrt 3 * D * P ≤ kept := by
  linarith

end W57.CageFanGrid
