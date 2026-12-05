import BSDResearch.RegisteredPairing

/-!
A coordinate formula for the registered finite-tuple regulator. The usual
integral basis-change theorem is already formalized in Tau Ceti's
MordellWeil/Regulator/Basic.lean, blob f0144a8752f11135d91d091560c4c56613f168e5.
The registered source is credited to @carterleffen. The desk notes credit
@natecdavis for earlier work on basis lifts (#153307), @pdxred for the
normalization audit (#93208), and @coulterj for two-primary lift invariance
(#715101). Here the input is the actual representative tuple in the registered
BSD formula, and two different integral bases and arbitrary lifts are allowed.
-/
namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing

open WeierstrassCurve
open scoped Classical BigOperators Matrix
variable {K : Type*} [Field K] [NumberField K] {E : Affine K} [E.IsElliptic]

noncomputable def gram {r : ℕ} (P : Fin r → E.Point) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j ↦ pairing (P i) (P j)

noncomputable def transformTuple {r s : ℕ} (P : Fin r → E.Point)
    (M : Matrix (Fin r) (Fin s) ℤ) (j : Fin s) : E.Point :=
  ∑ i, M i j • P i

private noncomputable def evalRight (P : E.Point) : E.Point →+ ℝ where
  toFun := pairing P
  map_zero' := by simp [pairing]
  map_add' := pairing_add_right P

private theorem pairing_comb_right {r : ℕ} (Q : E.Point) (P : Fin r → E.Point)
    (a : Fin r → ℤ) :
    pairing Q (∑ i, a i • P i) = ∑ i, (a i : ℝ) * pairing Q (P i) := by
  change (evalRight Q) (∑ i, a i • P i) = _
  simp only [map_sum, map_zsmul, zsmul_eq_mul] <;> rfl

private theorem pairing_comb_left {r : ℕ} (P : Fin r → E.Point) (Q : E.Point)
    (a : Fin r → ℤ) :
    pairing (∑ i, a i • P i) Q = ∑ i, (a i : ℝ) * pairing (P i) Q := by
  rw [pairing_comm, pairing_comb_right]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg ((a i : ℝ) * ·) (pairing_comm Q (P i))

theorem gram_transformTuple {r s : ℕ} (P : Fin r → E.Point)
    (M : Matrix (Fin r) (Fin s) ℤ) :
    gram (transformTuple P M) =
      (M.map (Int.castRingHom ℝ))ᵀ * gram P * M.map (Int.castRingHom ℝ) := by
  ext j k
  change pairing (∑ i, M i j • P i) (∑ b, M b k • P b) = _
  rw [pairing_comb_right, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [pairing_comb_left, Matrix.mul_apply, mul_comm] <;> rfl

theorem regulator_transformTuple {r : ℕ} (P : Fin r → E.Point)
    (M : Matrix (Fin r) (Fin r) ℤ) :
    regulator (transformTuple P M) = |(M.det : ℝ)| ^ 2 * regulator P := by
  change |(gram (transformTuple P M)).det| = |(M.det : ℝ)| ^ 2 * |(gram P).det|
  have hd : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det M).symm
  rw [gram_transformTuple, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd, abs_mul, abs_mul]
  change (|(M.det : ℝ)| * |(gram P).det|) * |(M.det : ℝ)| = _
  ring

theorem regulator_eq_of_unimodular_lifts {r : ℕ} (P Q : Fin r → E.Point)
    (M : Matrix (Fin r) (Fin r) ℤ) (hunimodular : M.det = 1 ∨ M.det = -1)
    (hlifts : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (Q i) =
      (Submodule.torsion ℤ E.Point).mkQ (transformTuple P M i)) :
    regulator Q = regulator P := by
  rw [regulator_eq_of_lifts Q (transformTuple P M) hlifts, regulator_transformTuple]
  rcases hunimodular with h | h <;> simp [h]

/-- Any two integral bases of the registered free quotient yield the same
regulator for every tuple lifting either basis, including at rank zero. -/
theorem regulator_eq_of_integral_basis_lifts {r : ℕ}
    (b b' : Module.Basis (Fin r) ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point))
    (P Q : Fin r → E.Point)
    (hP : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) = b i)
    (hQ : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (Q i) = b' i) :
    regulator Q = regulator P := by
  let M := b.toMatrix b'
  have lifts (j : Fin r) :
      (Submodule.torsion ℤ E.Point).mkQ (Q j) =
        (Submodule.torsion ℤ E.Point).mkQ (transformTuple P M j) := by
    rw [hQ, transformTuple, map_sum]
    simp only [map_zsmul, hP, M, Module.Basis.toMatrix_apply]
    exact (b.sum_repr (b' j)).symm
  letI : Invertible M := b.invertibleToMatrix b'
  have hu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_of_invertible M)
  have habs : |M.det| = 1 := Int.isUnit_iff_abs_eq.mp hu
  rw [regulator_eq_of_lifts Q (transformTuple P M) lifts, regulator_transformTuple,
    ← Int.cast_abs, habs]
  norm_num

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing

#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.gram_transformTuple
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.regulator_transformTuple
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.regulator_eq_of_unimodular_lifts
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.RegisteredPairing.regulator_eq_of_integral_basis_lifts
