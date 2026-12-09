import ExactOffset

namespace A154258.OriginalPoint64809317
open A154258.ExactOffset

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def divisors : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 2, 967, 3, 2, 3, 5, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 31, 2, 5, 97, 2, 5, 3019, 2, 43, 37, 2, 5, 5,
  0, 0, 7, 2, 3, 17, 2, 7, 3, 2, 7, 47, 2, 17, 7,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 5, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3,
  0, 0, 5, 2, 17, 2027, 2, 31, 5, 2, 29, 5, 2, 593, 17,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 17, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3,
  0, 0, 7, 2, 3, 4259, 2, 7, 3, 2, 7, 4133, 2, 31, 7,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 17, 2, 3, 7, 2, 5, 3, 2, 109, 7, 2, 5, 5,
  0, 0, 13, 2, 3, 5, 2, 53, 3, 2, 5, 107, 2, 13, 11,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 353, 2, 31, 5, 2, 11, 2939, 2, 5, 677, 2, 11, 29,
  0, 0, 3, 2, 53, 3, 2, 3, 3307, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 5, 2, 3, 7, 2, 619, 3, 2, 11, 5, 2, 7, 113,
  0, 0, 11, 2, 13, 3511, 2, 4651, 11, 2, 13, 11, 2, 3739, 37,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 5, 2, 3, 31, 2, 17, 3, 2, 11, 5, 2, 43, 31,
  0, 0, 3, 2, 13, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 17, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3,
  0, 0, 3, 2, 5, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0,
  0, 0, 5, 2, 7, 37, 2, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem rows : ∀ u : Fin 29, ∀ v : Fin 15,
    checksRow 64809317 317980 15 28 7 divisors u.val v.val := by decide +kernel

private theorem ordinary : 317980 < Nat.fib 29 := by decide +kernel
private theorem square : 317980 < Nat.fib 15 ^ 2 := by decide +kernel

theorem witness_prime : Nat.Prime 64491337 := by
  apply prime_from_square_grid (side := 90) (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem unique_minimum_indices {i j : Nat} (hi : 1 < i) (hj : 1 < j)
    (price : cost i j = 317980) : i=28 ∧ j=7 :=
  unique_indices ordinary square rows hi hj price

theorem exact_budget (cap : Nat) : Budget 64809317 cap ↔ 317980 ≤ cap := by
  constructor
  · rintro ⟨p,i,j,prime,_,hi,hj,eligible,limit,sum⟩
    exact (lower_bound ordinary square rows prime hi hj eligible sum).trans limit
  · intro h
    refine ⟨64491337,28,7,witness_prime,⟨32245668,by decide⟩,by decide,by decide,
      Or.inl ⟨158905, by decide +kernel⟩,?_,by decide +kernel⟩
    exact le_trans (by decide +kernel : cost 28 7 ≤ 317980) h

#print axioms witness_prime
#print axioms unique_minimum_indices
#print axioms exact_budget
end A154258.OriginalPoint64809317
