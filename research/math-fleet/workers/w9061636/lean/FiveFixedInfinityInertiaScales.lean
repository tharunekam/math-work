import FiveChosenRootInertia
import FiveFixedInfinityIntegralCurveAction

namespace BealCM.FiveFibre.IntegralTower

noncomputable section

/-- The pointed centre and scale identities determine how the fixed
exceptional branch denominator transforms over the coefficient ring. -/
theorem pointed_fixed_infinity_scales
    {R : Type*} [CommRing R]
    (sigma : R ≃+* R) (A lambda beta bi r s l q d : R)
    (inverse : beta * bi = 1) (fixedS : sigma s = s)
    (valueA : A * beta = r - s)
    (betaScale : sigma beta * q = beta)
    (pointedScale : sigma (lambda * beta) * l = lambda * beta)
    (pointedCentre : (lambda * beta) * d = sigma r - r) :
    sigma A = q * A + sigma lambda * l * d ∧
      q * lambda = sigma lambda * l := by
  have transformedInverse : sigma beta * sigma bi = 1 := by
    rw [← map_mul, inverse, map_one]
  have cancel (x y : R) (equality : x * sigma beta = y * sigma beta) : x = y := by
    calc
      x = (x * sigma beta) * sigma bi := by rw [mul_assoc, transformedInverse, mul_one]
      _ = (y * sigma beta) * sigma bi := by rw [equality]
      _ = y := by rw [mul_assoc, transformedInverse, mul_one]
  have scale : q * lambda = sigma lambda * l := by
    apply cancel
    calc
      (q * lambda) * sigma beta = lambda * (sigma beta * q) := by ring
      _ = lambda * beta := by rw [betaScale]
      _ = sigma (lambda * beta) * l := pointedScale.symm
      _ = (sigma lambda * l) * sigma beta := by rw [map_mul]; ring
  refine ⟨?_, scale⟩
  apply cancel
  calc
    sigma A * sigma beta = sigma (A * beta) := (map_mul sigma A beta).symm
    _ = sigma r - s := by rw [valueA, map_sub, fixedS]
    _ = (r - s) + (lambda * beta) * d := by rw [pointedCentre]; ring
    _ = A * beta + (lambda * beta) * d := by rw [valueA]
    _ = (q * A + sigma lambda * l * d) * sigma beta := by
      rw [← scale]
      calc
        A * beta + (lambda * beta) * d =
            (A + lambda * d) * beta := by ring
        _ = (A + lambda * d) * (sigma beta * q) := by rw [betaScale]
        _ = _ := by ring

/-- The same chosen Hensel centre used by the registered model gives
the wild and tame unit denominator multipliers. -/
theorem chosen_fixed_infinity_scales
    {R : Type*} [CommRing R] (a i : R) (hi : i ^ 2 = -1)
    (r0 r1 dr bi : BinaryRing a) (s : R) (A : (BinaryRing a)ˣ)
    (wildRoot : wildAutomorphism a r0 = r1)
    (tameRoot : tameAutomorphism a i hi r0 = r0)
    (difference : (zetaB a - 1) * dr = r1 - r0)
    (inverse : betaB a * bi = 1)
    (valueA : (A : BinaryRing a) = (r0 - constant a s) * bi) :
    let lambda := zetaB a - 1
    let d := dr * bi
    let T := wildAutomorphism a
    let Q := tameAutomorphism a i hi
    T (A : BinaryRing a) =
        zetaB a ^ 4 * (A : BinaryRing a) + T lambda * zetaB a ^ 4 * d ∧
      zetaB a ^ 4 * lambda = T lambda * zetaB a ^ 4 ∧
      Q (A : BinaryRing a) =
        (A : BinaryRing a) + Q lambda * (-zetaB a) * 0 ∧
      lambda = Q lambda * (-zetaB a) := by
  let lambda := zetaB a - 1
  let T := wildAutomorphism a
  let Q := tameAutomorphism a i hi
  obtain ⟨scaleT, centreT, _, scaleQ, centreQ, _⟩ :=
    chosen_pointed_scales a i hi r0 r1 dr bi wildRoot tameRoot difference inverse
  have value : (A : BinaryRing a) * betaB a = r0 - constant a s := by
    rw [valueA]
    calc
      ((r0 - constant a s) * bi) * betaB a =
          (r0 - constant a s) * (betaB a * bi) := by ring
      _ = _ := by rw [inverse, mul_one]
  have betaT : T (betaB a) * zetaB a ^ 4 = betaB a := by
    change binaryWild a (betaB a) * zetaB a ^ 4 = betaB a
    rw [binaryWild_beta]
    calc
      (zetaB a * betaB a) * zetaB a ^ 4 = betaB a * zetaB a ^ 5 := by ring
      _ = betaB a := by rw [zetaB_fifth, mul_one]
  have betaQ : Q (betaB a) * 1 = betaB a := by
    change binaryTame a i hi (betaB a) * 1 = betaB a
    rw [binaryTame_beta, mul_one]
  obtain ⟨centreWild, scaleWild⟩ :=
    pointed_fixed_infinity_scales T (A : BinaryRing a) lambda (betaB a) bi r0
      (constant a s) (zetaB a ^ 4) (zetaB a ^ 4) (dr * bi) inverse
      (binaryWild_constant a s) value betaT scaleT centreT
  obtain ⟨centreTame, scaleTame⟩ :=
    pointed_fixed_infinity_scales Q (A : BinaryRing a) lambda (betaB a) bi r0
      (constant a s) (-zetaB a) 1 0 inverse
      (binaryTame_constant a i hi s) value betaQ scaleQ centreQ
  exact ⟨centreWild, scaleWild, by simpa only [one_mul] using centreTame,
    by simpa only [one_mul] using scaleTame⟩

#print axioms pointed_fixed_infinity_scales
#print axioms chosen_fixed_infinity_scales

end
end BealCM.FiveFibre.IntegralTower
