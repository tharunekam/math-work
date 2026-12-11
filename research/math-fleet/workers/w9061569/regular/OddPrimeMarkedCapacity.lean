import Mathlib

namespace Erdos552

theorem marked_witt_capacity (b e o o' a a' m : ℕ)
    (hb : b = 2 * e + o + o')
    (ha : a ≤ o) (ha' : a' ≤ o') (hm : m ≤ e) :
    2 * m + a + a' ≤ b := by
  omega

theorem marked_witt_saturated_zero (b a a' m : ℕ)
    (hb : b = a + a') (hm : 2 * m + a + a' ≤ b) : m = 0 := by
  omega

theorem marked_witt_capacity_remainder (b a a' m : ℕ)
    (hb : 2 * m + a + a' ≤ b)
    (hp : b % 2 = (a + a') % 2) :
    ∃ e : ℕ, b = 2 * e + a + a' ∧ m ≤ e := by
  refine ⟨(b - (a + a')) / 2, ?_, ?_⟩ <;> omega

theorem marked_witt_size_two_impossible (e o o' : ℕ)
    (hb : 2 = 2 * e + o + o')
    (ho : 1 ≤ o) (ho' : 1 ≤ o') (he : 1 ≤ e) : False := by
  omega

theorem marked_pair_symmetry {ι κ R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (A : Matrix ι ι R) (X Z : Matrix ι κ R)
    (hA : A.transpose = A) (hZ : Z = A * X) :
    X.transpose * Z = Z.transpose * X := by
  simp only [hZ, Matrix.transpose_mul, hA, Matrix.mul_assoc]

theorem marked_pair_square_moment {ι κ R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (A B : Matrix ι ι R) (X Z : Matrix ι κ R)
    (hA : A.transpose = A) (hZ : Z = A * X) (hB : B = A * A) :
    Z.transpose * Z = X.transpose * B * X := by
  simp only [hZ, hB, Matrix.transpose_mul, hA, Matrix.mul_assoc]

end Erdos552

#print axioms Erdos552.marked_witt_capacity
#print axioms Erdos552.marked_witt_saturated_zero
#print axioms Erdos552.marked_witt_capacity_remainder
#print axioms Erdos552.marked_witt_size_two_impossible
#print axioms Erdos552.marked_pair_symmetry
#print axioms Erdos552.marked_pair_square_moment
