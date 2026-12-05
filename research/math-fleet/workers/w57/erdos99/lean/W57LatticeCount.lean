import FormalConjectures.ErdosProblems.«99»
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The cell cover and area estimate below extract @Stratkoss's lattice-index count from
`OMA.R_Erdos99_erdos_99_R3.circular_hex_packing_exists` (canonical R3).
Exposing the indices permits finite translation averages on finer meshes.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory
open scoped InnerProductSpace Topology BigOperators

namespace W57.Lattice

noncomputable def point (z : ℤ × ℤ) : ℝ² :=
  WithLp.toLp 2 ![(z.1 : ℝ) + (z.2 : ℝ) / 2, Real.sqrt 3 / 2 * (z.2 : ℝ)]

theorem centered_count (n : ℕ) :
    ∃ S : Finset (ℤ × ℤ), n < S.card ∧ ∀ z ∈ S,
      ‖point z‖ ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) / 2 + 5 / 4 := by
  classical
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by nlinarith
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let r0 : ℝ := 1 / 2 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + 1 / 2
  let r : ℝ := r0 + 3 / 4
  have hr0_pos : 0 < r0 := by positivity
  let φ : ℤ × ℤ → ℝ² := fun z =>
    WithLp.toLp 2 ![(z.1 : ℝ) + (z.2 : ℝ) / 2, Real.sqrt 3 / 2 * (z.2 : ℝ)]
  have hφ0 : ∀ z : ℤ × ℤ, (φ z) 0 = (z.1 : ℝ) + (z.2 : ℝ) / 2 := fun _ => rfl
  have hφ1 : ∀ z : ℤ × ℤ, (φ z) 1 = Real.sqrt 3 / 2 * (z.2 : ℝ) := fun _ => rfl
  let M : ℤ := Int.ceil (2 * r) + 1
  let boxZ : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let S : Finset (ℤ × ℤ) := boxZ.filter (fun z => ‖φ z‖ ≤ r)
  have hmem_S : ∀ z : ℤ × ℤ, ‖φ z‖ ≤ r → z ∈ S := by
    intro z hnr
    have hc0 : |(φ z) 0| ≤ ‖φ z‖ := by simpa using PiLp.norm_apply_le (φ z) 0
    have hc1 : |(φ z) 1| ≤ ‖φ z‖ := by simpa using PiLp.norm_apply_le (φ z) 1
    have hv_abs : |(z.2 : ℝ)| ≤ 2 * r := by
      have h1 : Real.sqrt 3 / 2 * |(z.2 : ℝ)| ≤ r := by
        have habs1 : |(φ z) 1| = Real.sqrt 3 / 2 * |(z.2 : ℝ)| := by
          rw [hφ1, abs_mul, abs_of_pos (half_pos hs3_pos)]
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hs3_gt1.le) (abs_nonneg (z.2 : ℝ))]
    have hu_abs : |(z.1 : ℝ)| ≤ 2 * r := by
      have h0 : |(z.1 : ℝ) + (z.2 : ℝ) / 2| ≤ r := by rw [← hφ0]; exact hc0.trans hnr
      have htri : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) + (z.2 : ℝ) / 2| + |(z.2 : ℝ)| / 2 := by
        have := abs_add_le ((z.1 : ℝ) + (z.2 : ℝ) / 2) (-(z.2 : ℝ) / 2)
        have heq : (z.1 : ℝ) + (z.2 : ℝ) / 2 + -(z.2 : ℝ) / 2 = (z.1 : ℝ) := by ring
        have habs : |-(z.2 : ℝ) / 2| = |(z.2 : ℝ)| / 2 := by
          rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [heq, habs] at this; exact this
      linarith
    have hM : 2 * r ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Int.le_ceil (2 * r)]
    have huM := abs_le.mp (hu_abs.trans hM)
    have hvM := abs_le.mp (hv_abs.trans hM)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hnr⟩
    · exact Finset.mem_Icc.mpr ⟨by exact_mod_cast huM.1, by exact_mod_cast huM.2⟩
    · exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hvM.1, by exact_mod_cast hvM.2⟩
  let cell : ℤ × ℤ → Set ℝ² := fun z =>
    WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 2 =>
      Set.Icc (![(φ z) 0 - 1 / 2, (φ z) 1 - Real.sqrt 3 / 4] i)
              (![(φ z) 0 + 1 / 2, (φ z) 1 + Real.sqrt 3 / 4] i))
  have hcover : Metric.ball (0 : ℝ²) r0 ⊆ ⋃ z ∈ S, cell z := by
    intro x hx
    have hxr0 : ‖x‖ < r0 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    let v : ℤ := ⌊2 / Real.sqrt 3 * x 1 + 1 / 2⌋
    let u : ℤ := ⌊x 0 - (v : ℝ) / 2 + 1 / 2⌋
    have hv_lo : (v : ℝ) ≤ 2 / Real.sqrt 3 * x 1 + 1 / 2 := Int.floor_le _
    have hv_hi : 2 / Real.sqrt 3 * x 1 + 1 / 2 < (v : ℝ) + 1 := Int.lt_floor_add_one _
    have hu_lo : (u : ℝ) ≤ x 0 - (v : ℝ) / 2 + 1 / 2 := Int.floor_le _
    have hu_hi : x 0 - (v : ℝ) / 2 + 1 / 2 < (u : ℝ) + 1 := Int.lt_floor_add_one _
    have hy1 : Real.sqrt 3 / 2 * (v : ℝ) - Real.sqrt 3 / 4 ≤ x 1 := by
      have hm := mul_le_mul_of_nonneg_left hv_lo (half_pos hs3_pos).le
      have hcancel : Real.sqrt 3 / 2 * (2 / Real.sqrt 3 * x 1 + 1 / 2) = x 1 + Real.sqrt 3 / 4 := by
        field_simp [hs3_pos.ne']; ring
      linarith
    have hy2 : x 1 ≤ Real.sqrt 3 / 2 * (v : ℝ) + Real.sqrt 3 / 4 := by
      have hm := mul_le_mul_of_nonneg_left hv_hi.le (half_pos hs3_pos).le
      have hcancel : Real.sqrt 3 / 2 * (2 / Real.sqrt 3 * x 1 + 1 / 2) = x 1 + Real.sqrt 3 / 4 := by
        field_simp [hs3_pos.ne']; ring
      linarith
    have hx1 : (u : ℝ) + (v : ℝ) / 2 - 1 / 2 ≤ x 0 := by linarith
    have hx2 : x 0 ≤ (u : ℝ) + (v : ℝ) / 2 + 1 / 2 := by linarith
    have hdiff_norm : ‖x - φ (u, v)‖ ≤ 3 / 4 := by
      have hsq : ‖x - φ (u, v)‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hφ0, hφ1]
        have hd0 : (x 0 - ((u : ℝ) + (v : ℝ) / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
        have hd1 : (x 1 - Real.sqrt 3 / 2 * (v : ℝ)) ^ 2 ≤ (Real.sqrt 3 / 4) ^ 2 := by nlinarith
        have hs4 : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by nlinarith [hs3_sq]
        linarith
      nlinarith [norm_nonneg (x - φ (u, v))]
    have huv_r : ‖φ (u, v)‖ ≤ r := by
      have htri : ‖φ (u, v)‖ ≤ ‖x‖ + ‖φ (u, v) - x‖ := norm_le_insert' (φ (u, v)) x
      rw [norm_sub_rev] at htri
      dsimp only [r]; linarith
    refine Set.mem_biUnion (hmem_S (u, v) huv_r) ?_
    simp only [cell, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
    intro i; fin_cases i
    · change (φ (u, v)) 0 - 1 / 2 ≤ x 0 ∧ x 0 ≤ (φ (u, v)) 0 + 1 / 2
      rw [hφ0]; exact ⟨hx1, hx2⟩
    · change (φ (u, v)) 1 - Real.sqrt 3 / 4 ≤ x 1 ∧ x 1 ≤ (φ (u, v)) 1 + Real.sqrt 3 / 4
      rw [hφ1]; exact ⟨hy1, hy2⟩
  have hvol_cell : ∀ z : ℤ × ℤ, volume (cell z) = ENNReal.ofReal (Real.sqrt 3 / 2) := by
    intro z
    have hmeas : MeasurableSet (Set.univ.pi fun i : Fin 2 =>
        Set.Icc (![(φ z) 0 - 1 / 2, (φ z) 1 - Real.sqrt 3 / 4] i)
                (![(φ z) 0 + 1 / 2, (φ z) 1 + Real.sqrt 3 / 4] i)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    dsimp only [cell]
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet]
    rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp only [Real.volume_Icc, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (φ z) 0 + 1 / 2 - ((φ z) 0 - 1 / 2) = 1 := by ring
    have h1 : (φ z) 1 + Real.sqrt 3 / 4 - ((φ z) 1 - Real.sqrt 3 / 4) = Real.sqrt 3 / 2 := by ring
    rw [h0, h1, ENNReal.ofReal_one, one_mul]
  have hvol_ball : volume (Metric.ball (0 : ℝ²) r0) = ENNReal.ofReal (Real.pi * r0 ^ 2) := by
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi_pos.le
    have hgam : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      have : (2 : ℝ) / 2 + 1 = 2 := by norm_num
      rw [this, Real.Gamma_two]
    rw [hsqpi, hgam, div_one, ← ENNReal.ofReal_pow hr0_pos.le,
      ← ENNReal.ofReal_mul (sq_nonneg r0)]
    congr 1; ring
  have hvol_le : ENNReal.ofReal (Real.pi * r0 ^ 2) ≤
      ENNReal.ofReal ((S.card : ℝ) * (Real.sqrt 3 / 2)) := by
    calc ENNReal.ofReal (Real.pi * r0 ^ 2)
        = volume (Metric.ball (0 : ℝ²) r0) := hvol_ball.symm
      _ ≤ volume (⋃ z ∈ S, cell z) := measure_mono hcover
      _ ≤ ∑ z ∈ S, volume (cell z) := MeasureTheory.measure_biUnion_finset_le S cell
      _ = ∑ _z ∈ S, ENNReal.ofReal (Real.sqrt 3 / 2) := by simp only [hvol_cell]
      _ = ENNReal.ofReal ((S.card : ℝ) * (Real.sqrt 3 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hreal_le : Real.pi * r0 ^ 2 ≤ (S.card : ℝ) * (Real.sqrt 3 / 2) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  have hr0_gt : (n : ℝ) * (Real.sqrt 3 / 2) < Real.pi * r0 ^ 2 := by
    have hsq_term : Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) ^ 2 =
        2 * Real.sqrt 3 / Real.pi * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hnonneg : 0 ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) := Real.sqrt_nonneg _
    have hr0_sq : 1 / 4 * (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + 1 / 4 ≤ r0 ^ 2 := by
      dsimp only [r0]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hr0_sq hpi_pos.le
    have hsimp : Real.pi * (1 / 4 * (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + 1 / 4) =
        (n : ℝ) * (Real.sqrt 3 / 2) + Real.pi / 4 := by
      field_simp [hpi_pos.ne']; ring
    linarith
  have hcard_gt : n < S.card := by
    have : (n : ℝ) < (S.card : ℝ) := by nlinarith
    exact_mod_cast this
  refine ⟨S, hcard_gt, ?_⟩
  intro z hz
  have hb : ‖φ z‖ ≤ r := (Finset.mem_filter.mp hz).2
  change ‖φ z‖ ≤ _
  dsimp only [r, r0] at hb
  linarith

#print axioms centered_count
end W57.Lattice
