import Mathlib

namespace Stormer

private theorem unit_times_pow_of_coprime {a b c : GaussianInt} {p : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) (hprod : a * b = c ^ p) :
    ∃ (z : GaussianInt) (u : GaussianIntˣ), a = (u : GaussianInt) * z ^ p := by
  have hrel := Associates.mk_isRelPrime_iff.mpr hab.isRelPrime
  have hprod' : Associates.mk a * Associates.mk b = (Associates.mk c) ^ p := by
    rw [Associates.mk_mul_mk, hprod, Associates.mk_pow]
  obtain ⟨d, hd⟩ := Associates.eq_pow_of_mul_eq_pow
    (Associates.mk_ne_zero.mpr ha) (Associates.mk_ne_zero.mpr hb)
    (fun _ h₁ h₂ hp => hp.not_isUnit (hrel h₁ h₂)) hprod'
  obtain ⟨z, rfl⟩ := Associates.mk_surjective d
  rw [← Associates.mk_pow] at hd
  obtain ⟨u, hu⟩ := (Associates.mk_eq_mk_iff_associated.mp hd).symm
  exact ⟨z, u, by simpa only [mul_comm] using hu.symm⟩

/-- Gaussian factorization of x+i after removing its factor 1+i.
The quotient and its conjugate have an explicit Bézout identity. -/
theorem extract_gaussian_power {x y p : ℕ} (heq : x ^ 2 + 1 = 2 * y ^ p) :
    ∃ (z : GaussianInt) (u : GaussianIntˣ),
      (⟨(x : ℤ), 1⟩ : GaussianInt) = (⟨1, 1⟩ : GaussianInt) *
        ((u : GaussianInt) * z ^ p) := by
  have hodd : ∃ n : ℕ, x = 2 * n + 1 := by
    refine ⟨x / 2, ?_⟩
    by_contra h
    have hx : x = 2 * (x / 2) := by omega
    have hs : x ^ 2 = 4 * (x / 2) ^ 2 := by
      calc
        x ^ 2 = (2 * (x / 2)) ^ 2 := congrArg (fun t : ℕ => t ^ 2) hx
        _ = _ := by ring
    omega
  obtain ⟨n, rfl⟩ := hodd
  let k : ℤ := n
  let a : GaussianInt := ⟨k + 1, -k⟩
  let b : GaussianInt := ⟨k + 1, k⟩
  have hcast : (2 * k + 1) ^ 2 + 1 = 2 * (y : ℤ) ^ p := by
    dsimp [k]
    exact_mod_cast heq
  have hnorm : 2 * k * (k + 1) + 1 = (y : ℤ) ^ p := by nlinarith
  have hprod : a * b = ((y : ℤ) : GaussianInt) ^ p := by
    rw [← Int.cast_pow]
    apply Zsqrtd.ext
    · simp only [a, b, Zsqrtd.re_mul, Zsqrtd.re_intCast]
      nlinarith [hnorm]
    · simp only [a, b, Zsqrtd.im_mul, Zsqrtd.im_intCast]
      ring
  let t := k * (k + 1)
  have hcop : IsCoprime a b := by
    refine ⟨(⟨k + 1 - t, k + t⟩ : GaussianInt), (⟨-t, -t⟩ : GaussianInt), ?_⟩
    apply Zsqrtd.ext
    all_goals simp [a, b, t]
    all_goals ring
  have ha : a ≠ 0 := by
    intro h
    have e : k + 1 = 0 := congrArg Zsqrtd.re h
    dsimp [k] at e
    omega
  have hb : b ≠ 0 := by
    intro h
    have e : k + 1 = 0 := congrArg Zsqrtd.re h
    dsimp [k] at e
    omega
  obtain ⟨z, u, hu⟩ := unit_times_pow_of_coprime ha hb hcop hprod
  refine ⟨z, u, ?_⟩
  rw [← hu]
  apply Zsqrtd.ext
  all_goals simp [a, k]
  all_goals ring

end Stormer
