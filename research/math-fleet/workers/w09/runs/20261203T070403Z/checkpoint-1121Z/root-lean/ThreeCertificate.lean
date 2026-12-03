import ThreeCoefficients
import ThreeNumbers

namespace MO121687.ThreeCertificate
open MvPolynomial Finset
open MO121687.CoefficientKernel MO121687.ThreeCoefficients MO121687.Full

/-- Integer numerator of the rounded side, with the largest gap first. -/
noncomputable def rightPoly (n : ℕ) (w : Array ℕ) : P3 :=
  ∑ i ∈ range 5, ∑ j ∈ range 5,
    C (weight w i j : ℚ)*tower 3 ![degree n-i-j,j,i]

noncomputable def numerator (n D : ℕ) (w : Array ℕ) : P3 :=
  C (2^n*D : ℚ)*(linear (n-2:ℕ) (n-1:ℕ) n)^(degree n) -
    C ((n:ℚ)^(degree n))*rightPoly n w

theorem coeff_rightPoly (n : ℕ) (w : Array ℕ) (hn : 5≤n) (m : Fin 3 →₀ ℕ)
    (hm : m 0+m 1+m 2=degree n) :
    (rightPoly n w).coeff m =
      ∑ i ∈ range 5, ∑ b ∈ range 5, (weight w i b:ℚ)*
        ((degree n-i-b).choose (m 0):ℚ)*((degree n-i-b-m 0+b).choose (m 1):ℚ) := by
  simp only [rightPoly,coeff_sum,coeff_C_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro b hb
  have hi' := mem_range.mp hi
  have hb' := mem_range.mp hb
  rw [coeff_tower_three]
  · ring
  · dsimp [degree] at hm ⊢
    omega

theorem numerator_coefficient {n D : ℕ} {w : Array ℕ} (hn : 5≤n)
    {k j : ℕ} (hk : k ≤ degree n) (hj : j ≤ degree n-k) :
    (numerator n D w).coeff (index k j (degree n-k-j)) =
      (leftCoeff n D k j:ℚ) - (rightCoeff n w k j:ℚ) := by
  have ht : k+j+(degree n-k-j)=degree n := by omega
  simp only [numerator,coeff_sub,coeff_C_mul]
  rw [coeff_linear _ _ _ _ _ (by simpa using ht),
    coeff_rightPoly _ _ hn _ (by simpa using ht)]
  simp only [index_zero,index_one,index_two,leftCoeff,rightCoeff,CertifiedChoose.choose_eq,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_sum]
  ring

theorem homogeneous_rightPoly (n : ℕ) (w : Array ℕ) (hn : 5≤n) :
    (rightPoly n w).IsHomogeneous (degree n) := by
  apply IsHomogeneous.sum
  intro i hi
  apply IsHomogeneous.sum
  intro b hb
  have hi' := mem_range.mp hi
  have hb' := mem_range.mp hb
  have he : degree n-i-b+b+i=degree n := by dsimp [degree]; omega
  simpa [Fin.sum_univ_three,he] using
    (homogeneous_tower 3 ![degree n-i-b,b,i]).C_mul (weight w i b:ℚ)

theorem homogeneous_numerator (n D : ℕ) (w : Array ℕ) (hn : 5≤n) :
    (numerator n D w).IsHomogeneous (degree n) := by
  exact ((homogeneous_linear (n-2:ℕ) (n-1:ℕ) n (degree n)).C_mul _).sub
    ((homogeneous_rightPoly n w hn).C_mul _)

/-- A true executable certificate proves every coefficient, with no omitted
degrees and no assumptions about the arithmetic evaluator. -/
theorem numerator_positive {n D : ℕ} {w : Array ℕ} (hn : 5≤n)
    (h : check n D w = true) : Positive (numerator n D w) := by
  apply positive_of_triangle (homogeneous_numerator n D w hn)
  intro k hk j hj
  rw [numerator_coefficient hn hk hj]
  apply sub_nonneg.mpr
  exact_mod_cast coefficient_bound h hk hj

#print axioms numerator_coefficient
#print axioms numerator_positive
end MO121687.ThreeCertificate
