import Mathlib

namespace W9061577.FixedDifference

private theorem cubic_mono {a b : ℤ} (h : a ≤ b) : a^3-a ≤ b^3-b := by
  rcases eq_or_lt_of_le h with rfl | hab
  · rfl
  have hp : 0 < (b-a)^2 := sq_pos_of_pos (by omega)
  have hsum : 0 < b^2+a*b+a^2 := by nlinarith [sq_nonneg (a+b)]
  have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b^2+a*b+a^2-1 by omega)
  nlinarith

private theorem not_one_cubic (z : ℤ) : z^3-z ≠ 210768 := by
  intro h
  by_cases hz : z ≤ 59
  · have hh := cubic_mono hz
    norm_num at hh
    omega
  · have hh := cubic_mono (show 60 ≤ z by omega)
    norm_num at hh
    omega

private def numerator (j z : ℤ) := 210768 - (z^3-z) - 2*j*(j^2-1)

private theorem finite_obstruction : ∀ i : Fin 60, ∀ k : Fin 119,
    let j : ℤ := i.val
    let z : ℤ := (k.val : ℤ) - 59
    0 < j → z % 2 = 1 → z ∣ j → 6*j ∣ numerator j z →
    ∀ v : ZMod 52, v^2 ≠ ((numerator j z / (6*j) : ℤ) : ZMod 52) := by
  decide +kernel

theorem odd_coordinate_not_dvd_pair {j r z : ℤ} (hzOdd : z % 2 = 1)
    (eqn : z^3-z+2*j*(j^2+3*r^2-1) = 210768) : ¬ z ∣ j := by
  intro hd
  have hj : 0 < j := by
    rcases lt_trichotomy j 0 with hn | h0 | hp
    · have hupper : z ≤ -j := Int.le_of_dvd (by omega) (dvd_neg.mpr hd)
      have hm := cubic_mono hupper
      have hjm := cubic_mono (show j ≤ 0 by omega)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show j ≤ 0 by omega) (sq_nonneg r)]
    · subst j
      exact False.elim (not_one_cubic z (by simpa using eqn))
    · exact hp
  have hupper := Int.le_of_dvd hj hd
  have hlower : -j ≤ z := by
    have hh := Int.le_of_dvd hj (show -z ∣ j by simpa using hd)
    omega
  have hc := cubic_mono hlower
  have hjmax : j^3-j ≤ 210768 := by
    nlinarith [mul_nonneg (le_of_lt hj) (sq_nonneg r)]
  have hj59 : j ≤ 59 := by
    by_contra hn
    have hh := cubic_mono (show 60 ≤ j by omega)
    norm_num at hh
    omega
  let i : Fin 60 := ⟨j.toNat, by omega⟩
  let k : Fin 119 := ⟨(z+59).toNat, by omega⟩
  have hi : (i.val : ℤ) = j := by dsimp [i]; omega
  have hk : (k.val : ℤ)-59 = z := by dsimp [k]; omega
  have table := finite_obstruction i k
  dsimp only at table
  rw [hi, hk] at table
  have hn : numerator j z = (6*j)*r^2 := by
    unfold numerator
    linear_combination -eqn
  have hq : numerator j z / (6*j) = r^2 := by
    rw [hn, mul_comm (6*j)]
    exact Int.mul_ediv_cancel _ (by omega)
  apply table hj hzOdd hd ⟨r^2, hn⟩ (r : ZMod 52)
  rw [hq, Int.cast_pow]

theorem no_integral_flex {j r z : ℤ} (hzOdd : z % 2 = 1)
    (eqn : z^3-z+2*j*(j^2+3*r^2-1) = 210768) :
    let A := 6*r^2-2
    6*A*j^2*z - 6*j*z^2 - 18*210768*j*z - 2*j - A^2*z ≠ 0 := by
  dsimp only
  intro hflex
  let A := 6*r^2-2
  have hd : z ∣ 2*j := by
    refine ⟨6*A*j^2 - 6*j*z - 18*210768*j - A^2, ?_⟩
    dsimp [A]
    linear_combination -hflex
  obtain ⟨u, hu⟩ := hd
  have hodd : z = 2*(z/2)+1 := by omega
  apply odd_coordinate_not_dvd_pair hzOdd eqn
  refine ⟨j-(z/2)*u, ?_⟩
  linear_combination -j*hodd - (z/2)*hu

end W9061577.FixedDifference
