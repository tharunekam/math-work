import QueueHoldingWedge

noncomputable section
namespace WastlundQueueHoldingWedge

open WastlundQueueHoldingProducts

/-- Center the arguments of the powers about the positive real axis. -/
theorem power_separator {t : ℂ} (ht : t ≠ 0) (L : ℕ)
    (hangle : (L : ℝ) * |t.arg| < Real.pi) :
    ∃ c : ℂ, ∀ j ≤ L, 0 < (c*t^j).re := by
  let b : ℝ := -((L : ℝ)/2)*t.arg
  refine ⟨Complex.exp ((b : ℂ)*Complex.I), ?_⟩
  intro j hj
  have hj' : (j : ℝ) ≤ L := Nat.cast_le.mpr hj
  have hcenter : |(j : ℝ)-(L : ℝ)/2| ≤ (L : ℝ)/2 :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], by linarith⟩
  have hmid : |b+(j : ℝ)*t.arg| < Real.pi/2 := by
    rw [show b+(j : ℝ)*t.arg = ((j : ℝ)-(L : ℝ)/2)*t.arg by dsimp [b]; ring, abs_mul]
    linarith [mul_le_mul_of_nonneg_right hcenter (abs_nonneg t.arg)]
  have hcos : 0 < Real.cos (b+(j : ℝ)*t.arg) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hmid)
  have hf : Complex.exp ((b : ℂ)*Complex.I) * t^j =
      ((‖t‖^j : ℝ) : ℂ) * Complex.exp (((b+(j : ℝ)*t.arg : ℝ) : ℂ)*Complex.I) := by
    calc
      _ = Complex.exp ((b : ℂ)*Complex.I) *
          (((‖t‖ : ℝ) : ℂ) * Complex.exp ((t.arg : ℂ)*Complex.I))^j := by
            rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
        have he : (((b+(j : ℝ)*t.arg : ℝ) : ℂ)*Complex.I) =
            (b : ℂ)*Complex.I+(j : ℂ)*((t.arg : ℂ)*Complex.I) := by push_cast; ring
        rw [he, Complex.exp_add]
        ring
  rw [hf]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  exact mul_pos (pow_pos (norm_pos_iff.mpr ht) _) hcos

theorem angle_nonzero {u : ℂ} {L : ℕ} (hu : 1-u ≠ 0)
    (hangle : (L : ℝ) * |(1-u).arg| < Real.pi) (ps : List Atom)
    (ha : ∀ p ∈ ps, admissible p ∧ p.scales.length ≤ L)
    (hm : 0 < (ps.map Atom.weight).sum) : eval u ps ≠ 0 := by
  obtain ⟨c,h⟩ := power_separator hu L hangle
  exact separated ps ha hm h

/-- Distance from 1 to the ray through t controls its angle. -/
theorem sin_arg_bound (t : ℂ) : |Real.sin t.arg| ≤ ‖1-t‖ := by
  have he : ‖1-t‖^2 = 1-2*t.re+‖t‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hs : (Real.sin t.arg)^2 ≤ ‖1-t‖^2 := by
    rw [he, ← Complex.norm_mul_cos_arg t]
    nlinarith only [Real.sin_sq_add_cos_sq t.arg, sq_nonneg (‖t‖-Real.cos t.arg)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa only [sq_abs] using hs)

/-- Largest centered disk contained in the universal path wedge when L ≥ 2. -/
theorem centered_angle {L : ℕ} (hL : 2 ≤ L) {u : ℂ}
    (hu : ‖u‖ < Real.sin (Real.pi/(L : ℝ))) :
    1-u ≠ 0 ∧ (L : ℝ) * |(1-u).arg| < Real.pi := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlim : ‖u‖ < 1 := hu.trans_le (Real.sin_le_one _)
  have hre : 0 < (1-u).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm u]
  have hn : 1-u ≠ 0 := by intro h; simpa [h] using hre
  have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
  have hs : Real.sin |(1-u).arg| ≤ ‖u‖ := by
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (Complex.abs_arg_le_pi _)]
    simpa only [sub_sub_cancel] using sin_arg_bound (1-u)
  refine ⟨hn, ?_⟩
  have hcut : |(1-u).arg| < Real.pi/(L : ℝ) := by
    by_contra! e
    have hh : -(Real.pi/2) ≤ Real.pi/(L : ℝ) := by
      have hp : 0 ≤ Real.pi/(L : ℝ) := div_nonneg Real.pi_pos.le hL'.le
      linarith [Real.pi_pos]
    exact (not_lt_of_ge (Real.sin_le_sin_of_le_of_le_pi_div_two hh ha e)) (hs.trans_lt hu)
  simpa only [mul_comm] using (lt_div_iff₀ hL').mp hcut

end WastlundQueueHoldingWedge
