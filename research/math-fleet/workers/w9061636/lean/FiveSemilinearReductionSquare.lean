import FiveCommonOpenEquivariance
import FiveClosedClearedActions

namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable {R F k : Type*} [CommRing R] [Field F] [Field k] [CharP k 5]

/-- The actual wild semilinear restriction reduces to the actual
conjugated closed wild action on every element of the common open. -/
theorem wild_reduction_square (f : R →+* F) (red : R →+* k)
    (X Y : F) (nonzero : Y ≠ 0)
    (σ : R ≃+* R) (Φ : F ≃+* F)
    (coefficients : ∀ r, Φ (f r) = f (σ r))
    (inertia : ∀ r, red (σ r) = red r)
    (z L d : Rˣ) (redz : red (z : R) = 1)
    (redL : red (L : R) = -1) (redd : red (d : R) = 1)
    (D : (openChart f X Y)ˣ)
    (χ : openChart f X Y ≃+* openChart f X Y)
    (restriction : ∀ s, ((χ s : openChart f X Y) : F) = Φ s)
    (denominator : ((D : openChart f X Y) : F) = f (L : R) - f (d : R) * X)
    (xaction : Φ X = f (z * Units.map σ.toRingHom L : Rˣ) * X /
      ((D : openChart f X Y) : F))
    (yaction : Φ Y = f ((Units.map σ.toRingHom L) ^ 2 * L : Rˣ) * Y /
      ((D : openChart f X Y) : F) ^ 3)
    (q : openChart f X Y →+* closedOpen k)
    (reduce_coefficients : ∀ r, q (coefficientMap f X Y r) =
      coefficientMap (closedConstants k) (closedX k) (closedY k) (red r))
    (reduce_x : q (abscissa f X Y) =
      abscissa (closedConstants k) (closedX k) (closedY k))
    (reduce_y : q ⟨Y, ordinate_mem f X Y⟩ =
      ⟨closedY k, ordinate_mem (closedConstants k) (closedX k) (closedY k)⟩) :
    q.comp χ.toRingHom = (conjugatedWildOpen k).toRingHom.comp q := by
  let c := coefficientMap f X Y
  let x₀ := abscissa (closedConstants k) (closedX k) (closedY k)
  let A : Rˣ := z * Units.map σ.toRingHom L
  let C : Rˣ := (Units.map σ.toRingHom L) ^ 2 * L
  have coefficient_action (r : R) : χ (c r) = c (σ r) := by
    apply Subtype.ext
    exact (restriction (c r)).trans (coefficients r)
  have redA : red (A : R) = -1 := by simp [A, inertia, redz, redL]
  have redC : red (C : R) = -1 := by simp [C, inertia, redL]
  have qA : q (c (A : R)) = -1 := by
    rw [reduce_coefficients, redA, map_neg, map_one]
  have qC : q (c (C : R)) = -1 := by
    rw [reduce_coefficients, redC, map_neg, map_one]
  have denominator_in_ring : (D : openChart f X Y) =
      c (L : R) - c (d : R) * abscissa f X Y := Subtype.ext denominator
  have reduced_denominator : q (D : openChart f X Y) = -1 - x₀ := by
    rw [denominator_in_ring, map_sub, map_mul, reduce_coefficients,
      reduce_coefficients, redL, redd, reduce_x]
    simp only [map_neg, map_one, one_mul]
  obtain ⟨generic_x, generic_y⟩ := clear_rational_open_action f X Y χ Φ
    restriction D (A : R) (C : R) xaction yaction
  refine rational_open_reduction_equivariance f X Y nonzero q χ
    (conjugatedWildOpen k) D (A : R) (C : R) ?_ generic_x generic_y ?_ ?_
  · intro r
    rw [coefficient_action, reduce_coefficients, inertia, reduce_coefficients,
      (conjugated_wild_cleared k).1]
  · rw [reduced_denominator, reduce_x, qA]
    simpa only [neg_one_mul] using (conjugated_wild_cleared k).2.1
  · rw [reduced_denominator, reduce_y, qC]
    simpa only [neg_one_mul] using (conjugated_wild_cleared k).2.2

/-- The actual tame semilinear restriction reduces to the corresponding
conjugated closed tame action, including the reciprocal ordinate sign. -/
theorem tame_reduction_square (f : R →+* F) (red : R →+* k)
    (X Y : F) (nonzero : Y ≠ 0)
    (σ : R ≃+* R) (Φ : F ≃+* F)
    (coefficients : ∀ r, Φ (f r) = f (σ r))
    (inertia : ∀ r, red (σ r) = red r)
    (z i L : Rˣ) (square : (i : R) ^ 2 = -1)
    (redz : red (z : R) = 1) (redL : red (L : R) = -1)
    (D : (openChart f X Y)ˣ)
    (χ : openChart f X Y ≃+* openChart f X Y)
    (restriction : ∀ s, ((χ s : openChart f X Y) : F) = Φ s)
    (denominator : ((D : openChart f X Y) : F) = f (L : R))
    (xaction : Φ X = f (-(z ^ 4 * Units.map σ.toRingHom L) : Rˣ) * X /
      ((D : openChart f X Y) : F))
    (yaction : Φ Y = f (i * z ^ 2 * (Units.map σ.toRingHom L) ^ 2 * L : Rˣ) * Y /
      ((D : openChart f X Y) : F) ^ 3)
    (q : openChart f X Y →+* closedOpen k)
    (reduce_coefficients : ∀ r, q (coefficientMap f X Y r) =
      coefficientMap (closedConstants k) (closedX k) (closedY k) (red r))
    (reduce_x : q (abscissa f X Y) =
      abscissa (closedConstants k) (closedX k) (closedY k))
    (reduce_y : q ⟨Y, ordinate_mem f X Y⟩ =
      ⟨closedY k, ordinate_mem (closedConstants k) (closedX k) (closedY k)⟩) :
    let ψ := conjugatedTameOpen k (-red (i : R))
      (by rw [neg_sq, ← map_pow, square, map_neg, map_one])
    q.comp χ.toRingHom = ψ.toRingHom.comp q := by
  have residual_square : red (i : R) ^ 2 = -1 := by
    rw [← map_pow, square, map_neg, map_one]
  let ψ := conjugatedTameOpen k (-red (i : R))
    (by simpa only [neg_sq] using residual_square)
  let c := coefficientMap f X Y
  let c₀ := coefficientMap (closedConstants k) (closedX k) (closedY k)
  let A : Rˣ := -(z ^ 4 * Units.map σ.toRingHom L)
  let C : Rˣ := i * z ^ 2 * (Units.map σ.toRingHom L) ^ 2 * L
  have coefficient_action (r : R) : χ (c r) = c (σ r) := by
    apply Subtype.ext
    exact (restriction (c r)).trans (coefficients r)
  have redA : red (A : R) = 1 := by simp [A, inertia, redz, redL]
  have redC : red (C : R) = -red (i : R) := by simp [C, inertia, redz, redL]
  have qA : q (c (A : R)) = 1 := by rw [reduce_coefficients, redA, map_one]
  have qC : q (c (C : R)) = -(c₀ (red (i : R))) := by
    rw [reduce_coefficients, redC, map_neg]
  have denominator_in_ring : (D : openChart f X Y) = c (L : R) := Subtype.ext denominator
  have reduced_denominator : q (D : openChart f X Y) = -1 := by
    rw [denominator_in_ring, reduce_coefficients, redL, map_neg, map_one]
  obtain ⟨generic_x, generic_y⟩ := clear_rational_open_action f X Y χ Φ
    restriction D (A : R) (C : R) xaction yaction
  refine rational_open_reduction_equivariance f X Y nonzero q χ ψ
    D (A : R) (C : R) ?_ generic_x generic_y ?_ ?_
  · intro r
    rw [coefficient_action, reduce_coefficients, inertia, reduce_coefficients,
      (conjugated_tame_cleared k (red (i : R)) residual_square).1]
  · rw [reduced_denominator, reduce_x, qA]
    simpa only [one_mul] using
      (conjugated_tame_cleared k (red (i : R)) residual_square).2.1
  · rw [reduced_denominator, reduce_y, qC]
    exact (conjugated_tame_cleared k (red (i : R)) residual_square).2.2

#print axioms wild_reduction_square
#print axioms tame_reduction_square
end
end BealCM.FiveFibre.CommonOpen
