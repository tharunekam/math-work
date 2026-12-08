import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith

open scoped NumberField

namespace Erdos132.RadialTrace

/-- A spoke equal to a host chord satisfies a monic equation over the algebraic integers. -/
theorem radius_integral {r a b : ℝ} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b)
    (h : r ^ 2 - r * a + b - 1 = 0) : IsIntegral ℤ r := by
  let A : integralClosure ℤ ℝ := ⟨a, ha⟩
  let B : integralClosure ℤ ℝ := ⟨b, hb⟩
  apply isIntegral_trans (R := ℤ) (A := integralClosure ℤ ℝ) r
  refine ⟨Polynomial.X ^ 2 + (Polynomial.C (-A) * Polynomial.X + Polynomial.C (B - 1)),
    Polynomial.monic_X_pow_add (by compute_degree), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C, map_neg, map_sub, map_one]
  change r ^ 2 + (-a * r + (b - 1)) = 0
  nlinarith only [h]

/-- At a positive rational radius different from one, a spoke can equal a chord
only at radius two or three. The two angles are rational multiples of π. -/
theorem rational_radius {r : ℝ} (q s : ℚ) (hr : 0 < r) (hoff : r ≠ 1)
    (hrat : ∃ x : ℚ, r = x)
    (h : r ^ 2 - r * (2 * Real.cos (q * Real.pi)) + 2 * Real.cos (s * Real.pi) - 1 = 0) :
    r = 2 ∨ r = 3 := by
  obtain ⟨k, hk⟩ := (radius_integral (Real.isIntegral_two_mul_cos_rat_mul_pi q)
    (Real.isIntegral_two_mul_cos_rat_mul_pi s) h).exists_int_iff_exists_rat.mp hrat
  have hle : r ≤ 3 := by
    by_contra! hh
    have hprod := mul_nonneg hr.le (sub_nonneg.mpr (Real.cos_le_one (q * Real.pi)))
    have hpos := mul_pos (sub_pos.mpr hh) (show 0 < r + 1 by linarith)
    nlinarith only [h, hprod, hpos, Real.neg_one_le_cos (s * Real.pi)]
  have hkpos : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by rwa [← hk])
  have hkle : k ≤ (3 : ℤ) := by exact_mod_cast (show (k : ℝ) ≤ 3 by rwa [← hk])
  have hkne : k ≠ (1 : ℤ) := by rintro rfl; simp at hk; exact hoff hk
  have hcases : k = 2 ∨ k = 3 := by omega
  rcases hcases with htwo | hthree
  · left; simpa [htwo] using hk
  · right; simpa [hthree] using hk

/-- At radius three equality forces the straight radial spoke and the diameter. -/
theorem three_traces {a b : ℝ} (ha : a ≤ 2) (hb : -2 ≤ b)
    (h : (3 : ℝ) ^ 2 - 3 * a + b - 1 = 0) : a = 2 ∧ b = -2 := by
  constructor <;> linarith

/-- A nonzero algebraic integer has a conjugate of modulus at least one.
Applied to a−1, the one-sided trace interval isolates a = 1 and a = 2. -/
theorem two_traces {K : Type*} [Field K] [NumberField K] {a b : K}
    (ha : IsIntegral ℤ a) (h : b = 2 * a - 3)
    (bounds : ∀ σ : K →+* ℂ, ∃ x y : ℝ,
      σ a = (x : ℂ) ∧ σ b = (y : ℂ) ∧ x ≤ 2 ∧ -2 ≤ y) :
    (a = 1 ∧ b = -1) ∨ (a = 2 ∧ b = 1) := by
  by_cases hone : a = 1
  · left
    refine ⟨hone, ?_⟩
    rw [h, hone]
    norm_num
  right
  let w : 𝓞 K := ⟨a - 1, ha.sub isIntegral_one⟩
  have hn : w ≠ 0 := by
    intro he
    have hz := congrArg (fun v : 𝓞 K => (v : K)) he
    exact hone (sub_eq_zero.mp (show a - 1 = 0 from hz))
  obtain ⟨σ, hab⟩ := NumberField.exists_conjugate_one_le_norm (K := K) hn
  obtain ⟨x, y, hx, hy, hle, hlo⟩ := bounds σ
  have hxy : y = 2 * x - 3 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, Complex.ofReal_mul, ← hx, ← hy, h, map_sub, map_mul]
    norm_num
  have hwr : σ (a - 1) = ((x - 1 : ℝ) : ℂ) := by simp [hx]
  have hnorm : 1 ≤ |x - 1| := by
    have hab' : 1 ≤ ‖σ (a - 1)‖ := hab
    simpa only [hwr, Complex.norm_real, Real.norm_eq_abs] using hab'
  have hx' : x = 2 := by
    rcases le_total 1 x with hpos | hneg
    · rw [abs_of_nonneg (sub_nonneg.mpr hpos)] at hnorm
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hneg)] at hnorm
      linarith
  have htwo : a = 2 := by
    apply σ.injective
    simp [hx, hx']
  exact ⟨htwo, by rw [h, htwo]; norm_num⟩


/-- Every embedding sends a root of unity to the unit circle, so its reciprocal
trace is real and lies between −2 and 2. -/
theorem embedding_trace {K : Type*} [Field K] (σ : K →+* ℂ) {z : K} {n : ℕ}
    (hn : n ≠ 0) (hz : z ^ n = 1) :
    ∃ t : ℝ, σ (z + z⁻¹) = (t : ℂ) ∧ -2 ≤ t ∧ t ≤ 2 := by
  have hp : (σ z) ^ n = 1 := by rw [← map_pow, hz, map_one]
  have hu := Complex.norm_eq_one_of_pow_eq_one hp hn
  have hh := Complex.abs_re_le_norm (σ z)
  rw [hu, abs_le] at hh
  refine ⟨2 * (σ z).re, ?_, by linarith [hh.1], by linarith [hh.2]⟩
  rw [map_add, map_inv₀, Complex.inv_eq_conj hu, Complex.add_conj]

/-- A number-field version with no conjugate bounds left as hypotheses. -/
theorem two_root_traces {K : Type*} [Field K] [NumberField K] {u v : K} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hu : u ^ m = 1) (hv : v ^ n = 1)
    (h : v + v⁻¹ = 2 * (u + u⁻¹) - 3) :
    (u + u⁻¹ = 1 ∧ v + v⁻¹ = -1) ∨ (u + u⁻¹ = 2 ∧ v + v⁻¹ = 1) := by
  have iu : IsIntegral ℤ u := IsIntegral.of_pow hm (by rw [hu]; exact isIntegral_one)
  have iui : IsIntegral ℤ u⁻¹ :=
    IsIntegral.of_pow hm (by rw [inv_pow, hu, inv_one]; exact isIntegral_one)
  apply two_traces (iu.add iui) h
  intro σ
  obtain ⟨x, hx, _, xhi⟩ := embedding_trace σ hm.ne' hu
  obtain ⟨y, hy, ylo, _⟩ := embedding_trace σ hn.ne' hv
  exact ⟨x, y, hx, hy, xhi, ylo⟩

#print axioms embedding_trace
#print axioms two_root_traces

#print axioms radius_integral
#print axioms rational_radius
#print axioms three_traces
#print axioms two_traces

end Erdos132.RadialTrace
