import RobustHalf
import W160Mask

/-! W160's heavy-core selector. The explicit finite-sum expansion below is
adapted from MathFleetExactMaskBridges (W17). -/

namespace W160VegaRounding

abbrev L (i : Fin 8) : V := Sum.inl i
abbrev R (i : Fin 8) : V := Sum.inr i

theorem univ_eq : (Finset.univ : Finset V) =
    {L 0, L 1, L 2, L 3, L 4, L 5, L 6, L 7,
     R 0, R 1, R 2, R 3, R 4, R 5, R 6, R 7} := by decide +kernel

theorem sum_V (f : V → ℝ) :
    (∑ z, f z) =
      f (Sum.inl 0) +
      f (Sum.inl 1) +
      f (Sum.inl 2) +
      f (Sum.inl 3) +
      f (Sum.inl 4) +
      f (Sum.inl 5) +
      f (Sum.inl 6) +
      f (Sum.inl 7) +
      f (Sum.inr 0) +
      f (Sum.inr 1) +
      f (Sum.inr 2) +
      f (Sum.inr 3) +
      f (Sum.inr 4) +
      f (Sum.inr 5) +
      f (Sum.inr 6) +
      f (Sum.inr 7) := by
  norm_num [univ_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring


def reference (x y : ℝ) : V → ℝ
  | Sum.inl p => if 3 ≤ p.val ∧ p.val ≤ 6 then x else 0
  | Sum.inr t => if t.val = 0 ∨ t.val = 3 ∨ t.val = 6 ∨ t.val = 7 then y else 0

theorem reference_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ z, 0 ≤ reference x y z := by
  intro z
  cases z with
  | inl p => simp only [reference]; split <;> positivity
  | inr t => simp only [reference]; split <;> positivity

theorem reference_mass (x y : ℝ) : (∑ z, reference x y z) = 4*x + 4*y := by
  rw [sum_V]
  norm_num [reference] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem reference_energy (x y : ℝ) : energy (reference x y) = 2*x^2 + 6*y^2 := by
  simp only [energy, sum_V]
  norm_num [adj, reference, Fin.ext_iff] <;> ring

theorem reference_energy_le (x y : ℝ) (hx : 1/16 ≤ x) (hy : 0 ≤ y)
    (htotal : x + y = 1/8) : energy (reference x y) ≤ 1/32 := by
  rw [reference_energy]
  have heq : y = 1/8 - x := by linarith
  rw [heq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1/8 - x by linarith)]

/-- Every capacity vector retaining all but 7/800 of one reference half has
an extreme half meeting exactly the energy bound in the Vega16 H2 goal. -/
theorem band_sparse_mask (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hwtotal : (∑ z, w z) = 1)
    (x y : ℝ) (hx : 1/16 ≤ x) (hy : 0 ≤ y) (hxy : x+y = 1/8)
    (hkeep : 1/2 - (∑ z, min (reference x y z) (w z)) ≤ 7/800) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1/2 ∧ 1/2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * energy (choose w I j) ≤ 1 := by
  have hm : (∑ z, reference x y z) = 1/2 := by rw [reference_mass]; linarith
  have ha : 0 ≤ x := by linarith
  obtain ⟨s, hs, hsum, hE⟩ := W160RobustHalf.of_deficit adj w (reference x y)
    hw (reference_nonneg ha hy) hwtotal hm (1/32) (7/800) (reference_energy_le x y hx hy hxy) hkeep
  apply mask_of_half w s hs hsum
  change energy s ≤ 1/32 + 7/800 at hE
  linarith

end W160VegaRounding
