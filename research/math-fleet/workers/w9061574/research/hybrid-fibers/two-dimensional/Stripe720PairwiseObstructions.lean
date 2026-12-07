import Mathlib

namespace Erdos203Work.Stripe720PairwiseObstructions

/-- If two linear forms vanish, their coefficients have equal reductions in that ring. -/
theorem coefficients_equal {R : Type*} [CommRing R] (x y m : R)
    (hx : 1 + x * m = 0) (hy : 1 + y * m = 0) : x = y := by
  have h : y - x = y * (1 + x * m) - x * (1 + y * m) := by ring
  rw [hx, hy, mul_zero, mul_zero, sub_self] at h
  exact (sub_eq_zero.mp h).symm

/-- Divisors which can each cover at most one witness must be as numerous as the witnesses. -/
theorem cardinality_bound {I P : Type*} [Fintype I] [Fintype P]
    (covers : P → I → Prop) (assigned : I → P)
    (hit : ∀ i, covers (assigned i) i)
    (unique : ∀ p i j, covers p i → covers p j → i = j) :
    Fintype.card I ≤ Fintype.card P := by
  apply Fintype.card_le_of_injective assigned
  intro i j eq
  apply unique (assigned i) i j (hit i)
  rw [eq]
  exact hit j

end Erdos203Work.Stripe720PairwiseObstructions
