import FiveRegisteredCorrespondenceScales
import FiveRealCorrespondenceLocalPoints

open Polynomial

namespace BealCM.FiveFibre.IntegralTower
open BealCM.RealCorrespondence
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual registered radical order and the same chosen root supply
both complete local branches over the genuine coefficient residue field. -/
theorem registered_local_correspondence_branches
    (y k : ℤ) (registered : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    {R κ : Type*} [CommRing R] [IsDomain R] [Field κ] [CharP κ 5]
    (red : R →+* κ) (surjective : Function.Surjective red) [IsLocalHom red]
    (I : Ideal R) (kernel : RingHom.ker red = I) [IsAdicComplete I R]
    (j : BinaryRing (-12 * (y : ℤ_[5])) →+* R)
    (embedding : Function.Injective j)
    (compatible : ∀ b,
      red (j b) = ZMod.castHom (dvd_refl 5) κ (residue (-12 * (y : ℤ_[5])) b))
    (center : BinaryRing (-12 * (y : ℤ_[5])))
    (near : (5 : BinaryRing (-12 * (y : ℤ_[5]))) ∣
      center - betaB (-12 * (y : ℤ_[5])))
    (x v : R) :
    let a := -12 * (y : ℤ_[5])
    let u := j (eta a)
    let beta := j (betaB a)
    let rho := j (zetaB a) * (j (zetaB a) + 1)
    let s := j center + u ^ 2 * beta * x
    let V := beta ^ 3 * v
    ∃ (fiveFactor inverse : R) (d W : Fin 2 → R),
      (5 : R) = u ^ 8 * fiveFactor ∧ beta * inverse = 1 ∧ u ≠ 0 ∧
      Function.Injective d ∧
      (∀ i, correspondence (5 * (k : R)) (j (realSqrtFive a)) s (u ^ 5 * V)
        (s + u ^ 2 * d i) = 0) ∧
      (∀ i, IsUnit (2 * scaledDenominator (5 * (k : R)) rho s V (d i) u)) ∧
      (∀ i, 2 * ordinateDenominator (5 * (k : R)) (j (realSqrtFive a)) s (u ^ 5 * V)
        (s + u ^ 2 * d i) * (u ^ 5 * W i) =
          ordinateNumerator (5 * (k : R)) (y : R) (j (realSqrtFive a))
            s (u ^ 5 * V) (s + u ^ 2 * d i)) ∧
      (∀ i, red (x + d i * inverse) =
        if i = 0 then red x + 2 else red x - 2) ∧
      (∀ i, red (W i * inverse ^ 3) = -(red v)) ∧
      scaledCorrespondencePolynomial (5 * (k : R)) rho s V fiveFactor u =
        C (4 * s ^ 2) * Finset.univ.prod (fun i : Fin 2 => X - C (d i)) := by
  classical
  let a := -12 * (y : ℤ_[5])
  let u := j (eta a)
  let beta := j (betaB a)
  let rho := j (zetaB a) * (j (zetaB a) + 1)
  let s := j center + u ^ 2 * beta * x
  let V := beta ^ 3 * v
  obtain ⟨fiveFactor, inverse, inverse_value, five, root_scale, _⟩ :=
    registered_correspondence_scales y registered
  obtain ⟨offset, center_value⟩ := chosen_root_center_offset center (betaB a) near
  have five_image : (5 : R) = u ^ 8 * j fiveFactor := by
    simpa only [map_ofNat, map_pow, map_mul] using congrArg j five
  have inverse_image : beta * j inverse = 1 := by
    simpa only [map_mul, map_one] using congrArg j inverse_value
  have root_image : j (realSqrtFive a) = u ^ 4 * rho := by
    simpa only [map_mul, map_pow, map_add, map_one] using congrArg j root_scale
  have center_image : j center = beta + 5 * j offset := by
    simpa only [map_add, map_mul, map_ofNat] using congrArg j center_value
  have branch : beta ^ 5 = -12 * (y : R) := by
    change j (betaB a) ^ 5 = _
    rw [← map_pow, betaB_fifth]
    change j (constantHom a (-12 * (y : ℤ_[5]))) = _
    simp [map_ofNat]
  have eta_nonzero : eta a ≠ 0 := by
    intro zero
    apply registered_zeta_ne_one y registered
    have equation := eta_square a
    rw [zero, zero_pow (by decide)] at equation
    exact sub_eq_zero.mp equation.symm
  have uniformizer_nonzero : u ≠ 0 := by
    simpa only [map_zero] using embedding.ne eta_nonzero
  have uniformizer_residue : red u = 0 := by
    change red (j (eta a)) = 0
    rw [compatible, residue_eta, map_zero]
  have zeta_residue : red (j (zetaB a)) = 1 := by
    rw [compatible, residue_zeta, map_one]
  have root_residue : red rho = 2 :=
    real_root_quotient_residue red (j (zetaB a)) zeta_residue
  have parameter_residue : red (5 * (k : R)) = 0 := by
    rw [map_mul, map_ofNat, CharP.cast_eq_zero κ 5, zero_mul]
  obtain ⟨d, W, injective, relations, denominators, numerators,
    abscissas, ordinates, factorization⟩ :=
    local_correspondence_branches red surjective I kernel
      (5 * (k : R)) (y : R) rho (j center) beta (j inverse) (j offset)
      x v (j fiveFactor) u center_image inverse_image branch five_image
      uniformizer_residue parameter_residue root_residue
  refine ⟨j fiveFactor, j inverse, d, W, five_image, inverse_image,
    uniformizer_nonzero, injective, ?_, denominators, ?_,
    abscissas, ordinates, factorization⟩
  · intro i
    rw [root_image]
    exact relations i
  · intro i
    rw [root_image]
    exact numerators i

#print axioms registered_local_correspondence_branches

end
end BealCM.FiveFibre.IntegralTower
