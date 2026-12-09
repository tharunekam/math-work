import FiveBoundaryInverseCoordinates
import FiveRealCorrespondencePolynomials

namespace BealCM.FiveFibre.ProjectiveCorrespondence

open BealCM.RealCorrespondence
noncomputable section

/-- A quadratic relation with unit leading coefficient and integral
remaining coefficients forces its root into the valuation ring. -/
theorem quadratic_root_nonnegative
    {L : Type*} [Field L]
    (nu : AddValuation L (WithTop ℤ)) (a b c z : L)
    (leading : nu a = 0) (linear : 0 ≤ nu b) (constant : 0 ≤ nu c)
    (relation : a * z ^ 2 + b * z + c = 0) :
    0 ≤ nu z := by
  by_contra! negative
  have finite : nu z ≠ ⊤ := by intro top; simp [top] at negative
  let n := (nu z).untop finite
  have value : (n : WithTop ℤ) = nu z := WithTop.coe_untop _ _
  have negativeN : n < 0 := WithTop.coe_lt_coe.mp (by rwa [value])
  have equality : a * z ^ 2 = -(b * z + c) := by linear_combination relation
  have lower : (n : WithTop ℤ) ≤ nu (b * z + c) := by
    apply nu.map_le_add
    · rw [nu.map_mul, ← value]
      exact le_add_of_nonneg_left linear
    · exact (by exact_mod_cast negativeN.le : (n : WithTop ℤ) ≤ 0).trans constant
  have leadingValue : nu (a * z ^ 2) = ((2 * n : ℤ) : WithTop ℤ) := by
    rw [nu.map_mul, leading, zero_add, nu.map_pow, ← value, ← WithTop.coe_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
  have equation := congrArg nu equality
  rw [leadingValue, nu.map_neg] at equation
  rw [← equation] at lower
  have integerLower := WithTop.coe_le_coe.mp lower
  omega

/-- The leading coefficient at the nonzero exceptional first abscissa
is a unit. The actual second abscissa and ordinate therefore extend to
the boundary valuation ring. -/
theorem boundary_second_coordinates_integral
    {k L : Type*} [Field k] [CharZero k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0)
    (A B r s : k) (nonzeroS : s ≠ 0)
    (U V z w : L)
    (positiveU : 0 < nu (U - c s)) (regularV : 0 ≤ nu V)
    (relation : correspondence (c A) (c r) U V z = 0)
    (secondPoint : w ^ 2 = freyValue (c A) (c B) z) :
    0 ≤ nu z ∧ 0 ≤ nu w := by
  have zeroU : nu U = 0 := by
    have comparison : nu (c s) < nu (U - c s) := by
      rw [coefficients s nonzeroS]
      exact positiveU
    exact (nu.map_eq_of_lt_sub comparison).trans (coefficients s nonzeroS)
  have regularU : 0 ≤ nu U := by rw [zeroU]
  let C := boundaryCoefficientMap nu c coefficients
  let u : boundaryValuationRing nu := ⟨U, regularU⟩
  let v : boundaryValuationRing nu := ⟨V, regularV⟩
  let linear : boundaryValuationRing nu :=
    -(C r + 1) * v + (C r - 3) * u ^ 3 + (C r + 5) * C A
  let constant : boundaryValuationRing nu :=
    (C r - 1) * u * v + (C r - 1) * u ^ 4 + (3 * C r + 5) * C A * u
  have leading : nu (4 * U ^ 2) = 0 := by
    rw [nu.map_mul, nu.map_pow, zeroU, nsmul_zero, add_zero]
    have four := coefficients (4 : k) (by norm_num)
    simpa only [map_ofNat] using four
  have equation :
      (4 * U ^ 2) * z ^ 2 + (linear : L) * z + (constant : L) = 0 := by
    change (4 * U ^ 2) * z ^ 2 +
      (-(c r + 1) * V + (c r - 3) * U ^ 3 + (c r + 5) * c A) * z +
      ((c r - 1) * U * V + (c r - 1) * U ^ 4 + (3 * c r + 5) * c A * U) = 0
    dsimp only [correspondence] at relation
    linear_combination relation
  have regularZ : 0 ≤ nu z :=
    quadratic_root_nonnegative nu (4 * U ^ 2) (linear : L) (constant : L) z
      leading linear.property constant.property equation
  let integralZ : boundaryValuationRing nu := ⟨z, regularZ⟩
  let value : boundaryValuationRing nu := freyValue (C A) (C B) integralZ
  have squareRelation : 1 * w ^ 2 + 0 * w + (-(value : L)) = 0 := by
    change 1 * w ^ 2 + 0 * w + -(freyValue (c A) (c B) z) = 0
    rw [one_mul, zero_mul, add_zero, secondPoint, add_neg_cancel]
  have regularW : 0 ≤ nu w :=
    quadratic_root_nonnegative nu 1 0 (-(value : L)) w
      (nu.map_one) (by simp) (by rw [nu.map_neg]; exact value.property) squareRelation
  exact ⟨regularZ, regularW⟩

/-- A finite point of the target odd chart cannot reduce to its
exceptional branch in the original sextic chart. -/
theorem boundary_target_separation
    {k L : Type*} [Field k] [Field L]
    (nu : AddValuation L (WithTop ℤ)) (c : k →+* L)
    (coefficients : ∀ a : k, a ≠ 0 → nu (c a) = 0)
    (X z : L) (s a b : k) (nonzeroB : b ≠ 0)
    (finite : z - c s ≠ 0)
    (coordinate : X = c a + c b / (z - c s))
    (regularX : 0 ≤ nu X) (regularZ : 0 ≤ nu z) :
    nu (z - c s) = 0 := by
  have regularA : 0 ≤ nu (c a) := (boundaryCoefficientMap nu c coefficients a).property
  have regularS : 0 ≤ nu (c s) := (boundaryCoefficientMap nu c coefficients s).property
  have regularDifference : 0 ≤ nu (X - c a) := nu.map_le_sub regularX regularA
  have nonnegative : 0 ≤ nu (z - c s) := nu.map_le_sub regularZ regularS
  have product : (X - c a) * (z - c s) = c b := by
    rw [coordinate, add_sub_cancel_left, div_mul_cancel₀ _ finite]
  have upper : nu (z - c s) ≤ 0 := by
    calc
      nu (z - c s) ≤ nu (X - c a) + nu (z - c s) :=
        le_add_of_nonneg_left regularDifference
      _ = nu ((X - c a) * (z - c s)) := (nu.map_mul _ _).symm
      _ = 0 := by rw [product, coefficients b nonzeroB]
  exact le_antisymm upper nonnegative

#print axioms quadratic_root_nonnegative
#print axioms boundary_second_coordinates_integral
#print axioms boundary_target_separation

end
end BealCM.FiveFibre.ProjectiveCorrespondence
