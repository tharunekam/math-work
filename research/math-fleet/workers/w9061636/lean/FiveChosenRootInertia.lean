import FiveRegisteredInertia
import FivePointedFunctionAction

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The original chosen Hensel roots carry both coefficient actions. This
statement retains the roots used in the monic reciprocal chart. -/
theorem chosen_galois_roots (y k : ℤ) (hc : y ^ 4 % 25 = 11 ∨ y ^ 4 % 25 = 21)
    (i : ℤ_[5]) (hi : i ^ 2 = -1)
    (r : Fin 5 → BinaryRing (-12 * (y : ℤ_[5])))
    (near : ∀ j, (5 : BinaryRing (-12 * (y : ℤ_[5]))) ∣
      r j - betaB _ * zetaB _ ^ j.val)
    (root : ∀ j, (sextic (constant _ (k : ℤ_[5]))
      (constant _ (-12 * (y : ℤ_[5])))).eval (r j) = 0) :
    wildAutomorphism (-12 * (y : ℤ_[5])) (r 0) = r 1 ∧
      tameAutomorphism (-12 * (y : ℤ_[5])) i hi (r 0) = r 0 := by
  let a := -12 * (y : ℤ_[5])
  let b := betaB a
  let z := zetaB a
  let u := constant a (k : ℤ_[5])
  let T := wildAutomorphism a
  let Q := tameAutomorphism a i hi
  haveI : IsDomain (BinaryRing a) := registered_integral_domain y hc
  have parameter_unit : IsUnit a := by
    simpa [a] using BealCM.registered_parameter_unit y hc
  have hb : residue a b ≠ 0 := by
    simpa [b] using (parameter_unit.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5)).ne_zero
  have near0 : (5 : BinaryRing a) ∣ r 0 - b := by simpa [b] using near 0
  have tc (t : ℤ_[5]) : T (constant a t) = constant a t := binaryWild_constant _ _
  have qc (t : ℤ_[5]) : Q (constant a t) = constant a t :=
    binaryTame_constant _ _ _ _
  have tb : T b = z * b := binaryWild_beta a
  have qb : Q b = b := binaryTame_beta a i hi
  have equation (j : Fin 5) :
      r j ^ 6 + 50 * u * r j ^ 3 - constant a a * r j + 125 * u ^ 2 = 0 := by
    simpa only [sextic_eval] using root j
  constructor
  · refine galois_frey_match (residue a) T b (constant a a) u (r 0) (r 1)
      (registered_five_ne_zero y hc) ?_ (tc _) (tc _) (betaB_fifth a)
      near0 ?_ (equation 0) (equation 1)
    · simpa [tb, z, map_mul] using hb
    · simpa [tb, b, z, mul_comm] using near 1
  · refine galois_frey_match (residue a) Q b (constant a a) u (r 0) (r 0)
      (registered_five_ne_zero y hc) ?_ (qc _) (qc _) (betaB_fifth a)
      near0 ?_ (equation 0) (equation 0)
    · simpa only [qb] using hb
    · simpa only [qb] using near0

/-- The three scale identities for each generator hold for the same
chosen centre and branch difference as the reciprocal model. -/
theorem chosen_pointed_scales {R : Type*} [CommRing R]
    (a i : R) (hi : i ^ 2 = -1)
    (r₀ r₁ D bi : BinaryRing a)
    (wild_root : wildAutomorphism a r₀ = r₁)
    (tame_root : tameAutomorphism a i hi r₀ = r₀)
    (difference : (zetaB a - 1) * D = r₁ - r₀)
    (inverse : betaB a * bi = 1) :
    let b := betaB a
    let z := zetaB a
    let μ := eta a ^ 5 * b ^ 3
    let d := D * bi
    let T := wildAutomorphism a
    let Q := tameAutomorphism a i hi
    T ((z - 1) * b) * z ^ 4 = (z - 1) * b ∧
    ((z - 1) * b) * d = T r₀ - r₀ ∧
    T μ * z ^ 2 = μ ∧
    Q ((z - 1) * b) * (-z) = (z - 1) * b ∧
    ((z - 1) * b) * 0 = Q r₀ - r₀ ∧
    Q μ * (-constant a i) = μ := by
  let b := betaB a
  let z := zetaB a
  let μ := eta a ^ 5 * b ^ 3
  let d := D * bi
  let T := wildAutomorphism a
  let Q := tameAutomorphism a i hi
  have hz : z ^ 5 = 1 := zetaB_fifth a
  have hin := constant_neg_one a i hi
  obtain ⟨wild_ordinate, tame_ordinate⟩ := normalized_ordinate_action
    (binaryWild a) (binaryTame a i hi) z (eta a) b (constant a i)
    hz (eta_square a) hin (binaryWild_eta a) (binaryWild_beta a)
    (binaryTame_eta a i hi) (binaryTame_beta a i hi)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change binaryWild a ((z - 1) * b) * z ^ 4 = _
    rw [map_mul, map_sub, map_one, binaryWild_zeta, binaryWild_beta]
    linear_combination ((z - 1) * b) * hz
  · rw [wild_root]
    calc
      ((z - 1) * b) * d = ((z - 1) * D) * (b * bi) := by dsimp [d]; ring
      _ = r₁ - r₀ := by rw [inverse, mul_one, difference]
  · change binaryWild a μ * z ^ 2 = μ
    rw [wild_ordinate]
    linear_combination μ * hz
  · change binaryTame a i hi ((z - 1) * b) * (-z) = _
    rw [map_mul, map_sub, map_one, binaryTame_zeta, binaryTame_beta]
    linear_combination -b * hz
  · rw [mul_zero, tame_root, sub_self]
  · change binaryTame a i hi μ * (-constant a i) = μ
    rw [tame_ordinate]
    linear_combination -μ * hin

/-- A coefficient restriction transports the pointed-scale equations
to the actual curve function field. -/
theorem mapped_pointed_action {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (σ : R ≃+* R) (Φ : F ≃+* F)
    (compatible : ∀ a, Φ (f a) = f (σ a))
    (U W : F) (fixU : Φ U = U) (fixW : Φ W = W)
    (r a μ l m d : R) (ha : f a ≠ 0) (hμ : f μ ≠ 0)
    (scale : σ a * l = a) (centre : a * d = σ r - r)
    (ordinate : σ μ * m = μ) :
    Φ ((U - f r) / f a) = f l * ((U - f r) / f a - f d) ∧
    Φ (W / f μ) = f m * (W / f μ) := by
  apply InertiaSupport.pointed_function_action Φ U W (f r) (f a) (f μ)
    (f l) (f m) (f d) ha hμ fixU fixW
  · rw [compatible, ← map_mul, scale]
  · rw [← map_mul, centre, map_sub, compatible]
  · rw [compatible, ← map_mul, ordinate]

#print axioms chosen_galois_roots
#print axioms chosen_pointed_scales
#print axioms mapped_pointed_action
end
end BealCM.FiveFibre.IntegralTower
