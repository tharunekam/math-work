import Mathlib

/-! Reduction of a binary integral quadratic form of quarter-discriminant 82.
The chosen integral basis has determinant +1, including after the comparison
with the swapped basis. -/
namespace Mordell82.Gauss

def value (a b c u v : ℤ) : ℤ := a * u ^ 2 + 2 * b * u * v + c * v ^ 2

def mixed (a b c u v s t : ℤ) : ℤ :=
  a * u * s + b * (u * t + v * s) + c * v * t

theorem discriminant_change (a b c u v s t : ℤ) :
    (mixed a b c u v s t) ^ 2 - value a b c u v * value a b c s t =
      (b ^ 2 - a * c) * (u * t - v * s) ^ 2 := by
  unfold mixed value
  ring

private theorem no_square (b : ℤ) : b ^ 2 ≠ 82 := by
  intro h
  by_cases lo : b ≤ -10
  · nlinarith [sq_nonneg (b + 10)]
  by_cases hi : 10 ≤ b
  · nlinarith [sq_nonneg (b - 10)]
  have pos : 0 ≤ (9 - b) * (9 + b) := mul_nonneg (by omega) (by omega)
  nlinarith

private theorem centered_pos (a b : ℤ) (ha : 0 < a) :
    ∃ q : ℤ, 2 * |b - q*a| ≤ a := by
  have lo := Int.emod_nonneg b (ne_of_gt ha)
  have hi := Int.emod_lt_of_pos b ha
  have div := Int.emod_add_mul_ediv b a
  by_cases h : 2 * (b % a) ≤ a
  · refine ⟨b / a, ?_⟩
    have same : b - b/a*a = b%a := by nlinarith [div]
    rw [same, abs_of_nonneg lo]
    exact h
  · refine ⟨b/a + 1, ?_⟩
    have same : b - (b/a + 1)*a = b%a-a := by nlinarith [div]
    rw [same, abs_of_nonpos (by omega : b%a-a ≤ 0)]
    omega

private theorem centered (a b : ℤ) (ha : a ≠ 0) :
    ∃ q : ℤ, 2 * |b - q*a| ≤ |a| := by
  by_cases pos : 0 < a
  · simpa [abs_of_pos pos] using centered_pos a b pos
  · obtain ⟨q, hq⟩ := centered_pos (-a) b (by omega)
    refine ⟨-q, ?_⟩
    simpa only [neg_mul, mul_neg, abs_of_neg (by omega : a < 0)] using hq

private theorem small_leading {A B C : ℤ} (disc : B ^ 2 - A * C = 82)
    (center : 2 * |B| ≤ |A|) (minimal : |A| ≤ |C|) : |A| ≤ 9 := by
  have hprod : |A| ^ 2 ≤ |A * C| := by
    rw [abs_mul, pow_two]
    exact mul_le_mul_of_nonneg_left minimal (abs_nonneg A)
  have eq : A * C = B ^ 2 - 82 := by linarith
  rw [eq] at hprod
  by_cases high : 0 ≤ B ^ 2 - 82
  · rw [abs_of_nonneg high] at hprod
    have bnd : |B| ≤ |A| := by linarith [abs_nonneg B]
    have sq : |B| ^ 2 ≤ |A| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg B) bnd 2
    simp only [sq_abs] at sq hprod
    linarith
  · rw [abs_of_neg (lt_of_not_ge high)] at hprod
    by_contra! large
    have ten : 10 ≤ |A| := by omega
    nlinarith [sq_nonneg (|A| - 10), sq_nonneg B]

/-- The two coefficient columns are an oriented integral basis. The displayed
absolute values lie in the integers. -/
theorem reduced_basis (a b c : ℤ) (disc : b ^ 2 - a*c = 82) :
    ∃ u v s t : ℤ, u*t-v*s = 1 ∧
      0 < |value a b c u v| ∧ |value a b c u v| ≤ 9 ∧
      2 * |mixed a b c u v s t| ≤ |value a b c u v| ∧
      (mixed a b c u v s t)^2 - value a b c u v * value a b c s t = 82 := by
  classical
  let P (n : ℕ) : Prop := ∃ u v s t : ℤ, u*t-v*s = 1 ∧
    (value a b c u v).natAbs = n
  have nonempty : ∃ n, P n :=
    ⟨(value a b c 1 0).natAbs, 1, 0, 0, 1, by decide, rfl⟩
  obtain ⟨u,v,s,t,det,minimum⟩ := Nat.find_spec nonempty
  have least (i j k l : ℤ) (h : i*l-j*k = 1) :
      |value a b c u v| ≤ |value a b c i j| := by
    have hn := Nat.find_min' nonempty
      (show P (value a b c i j).natAbs from ⟨i,j,k,l,h,rfl⟩)
    rw [← minimum] at hn
    simpa only [Int.natCast_natAbs] using
      (show ((value a b c u v).natAbs : ℤ) ≤ ((value a b c i j).natAbs : ℤ) by
        exact_mod_cast hn)
  have hd (i j k l : ℤ) (h : i*l-j*k = 1) :
      (mixed a b c i j k l)^2 - value a b c i j * value a b c k l = 82 := by
    rw [discriminant_change, disc, h] <;> norm_num
  have nz : value a b c u v ≠ 0 := by
    intro bad
    have h := hd u v s t det
    rw [bad, zero_mul, sub_zero] at h
    exact no_square _ h
  obtain ⟨q,hq⟩ := centered (value a b c u v) (mixed a b c u v s t) nz
  let S := s - q*u
  let T := t - q*v
  have orientation : u*T-v*S=1 := by
    dsimp [S,T]
    linear_combination det
  have mixed_shear : mixed a b c u v S T =
      mixed a b c u v s t - q*value a b c u v := by
    dsimp [S,T,mixed,value]
    ring
  have hc : 2*|mixed a b c u v S T| ≤ |value a b c u v| := by
    rw [mixed_shear]
    exact hq
  have flip : S*(-v)-T*(-u)=1 := by linear_combination orientation
  have hmin := least S T (-u) (-v) flip
  exact ⟨u,v,S,T,orientation,abs_pos.mpr nz,
    small_leading (hd u v S T orientation) hc hmin,hc,hd u v S T orientation⟩

theorem mordell_reduced_basis (x y : ℤ) (eqn : x^2 - y^3 = 82) :
    ∃ u v s t : ℤ, u*t-v*s = 1 ∧
      0 < |value y x (y^2) u v| ∧ |value y x (y^2) u v| ≤ 9 ∧
      2 * |mixed y x (y^2) u v s t| ≤ |value y x (y^2) u v| ∧
      (mixed y x (y^2) u v s t)^2 -
        value y x (y^2) u v * value y x (y^2) s t = 82 := by
  apply reduced_basis
  linear_combination eqn

end Mordell82.Gauss
#print axioms Mordell82.Gauss.discriminant_change
#print axioms Mordell82.Gauss.reduced_basis
#print axioms Mordell82.Gauss.mordell_reduced_basis
