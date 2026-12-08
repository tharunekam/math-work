import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RamseyWalshDyadic

/-- The Boolean character expansion which gives the diagonal powers of two
between the integer inclusion evaluations and the subset zeta matrix. -/
theorem character_expansion {I R : Type*} [CommRing R] (S : Finset I) (x : I → R) :
    ∏ i ∈ S, (1+(-2)*x i) =
      ∑ T ∈ S.powerset, (-2:R)^T.card * ∏ i ∈ T, x i := by
  classical
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using
    (Finset.prod_one_add (f := fun i => (-2:R)*x i) S)

/-- The largest grade in a down-set has dyadic denominator at most its size. -/
theorem downset_denominator_le {I : Type*} (D : Finset (Finset I)) (S : Finset I)
    (h : ∀ T ⊆ S, T ∈ D) : 2^S.card ≤ D.card := by
  classical
  rw [← Finset.card_powerset]
  exact Finset.card_le_card (fun T hT => h T (Finset.mem_powerset.mp hT))

/-- An integer minor of signed dyadic determinant remains full rank in any
field in which two is nonzero. -/
theorem full_rank_of_dyadic_det {I F : Type*} [Fintype I] [DecidableEq I] [Field F]
    (A : Matrix I I ℤ) (j : ℕ) (h : A.det = 2^j ∨ A.det = -(2^j))
    (h2 : (2:F) ≠ 0) : ((Int.castRingHom F).mapMatrix A).rank = Fintype.card I := by
  apply Matrix.rank_of_det_ne_zero
  rw [← (Int.castRingHom F).map_det]
  rcases h with h | h <;> rw [h] <;> simp [h2]

end RamseyWalshDyadic

#print axioms RamseyWalshDyadic.character_expansion
#print axioms RamseyWalshDyadic.downset_denominator_le
#print axioms RamseyWalshDyadic.full_rank_of_dyadic_det
