import ExactOffset

namespace A154258.OriginalPoint51286929
open A154258.ExactOffset

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def divisors : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 31, 2, 107, 3079, 2, 4871, 7, 2, 11, 13, 2, 151, 59,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 5, 2, 3, 179, 2, 19, 3, 2, 1201, 5, 2, 659, 11,
  0, 0, 3, 2, 5, 3, 2, 3, 163, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 5, 2, 7, 101, 2, 191, 5, 2, 881, 5, 2, 967, 6607,
  0, 0, 7, 2, 3, 3259, 2, 7, 3, 2, 7, 17, 2, 61, 7,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 11, 2, 5, 23, 2, 5, 11, 2, 17, 11, 2, 5, 5,
  0, 0, 3, 2, 43, 3, 2, 3, 17, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 103, 3, 2, 3, 5, 2, 3, 3, 2, 3, 3,
  0, 0, 3, 2, 7, 3, 2, 3, 19, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 7, 2, 3, 109, 2, 7, 3, 2, 7, 59, 2, 11, 7,
  0, 0, 23, 2, 61, 971, 2, 113, 7, 2, 2153, 257, 2, 601, 613,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 5417, 3, 2, 3, 2153, 2, 3, 3, 2, 3, 3,
  0, 0, 11, 2, 3, 83, 2, 5, 3, 2, 127, 11, 2, 5, 5,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 1747, 3, 2, 3, 7, 2, 3, 3, 2, 3, 3,
  0, 0, 2903, 2, 7, 17, 2, 13, 41, 2, 23, 47, 2, 17, 13,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3187, 2, 5, 61, 2, 5, 17, 2, 17, 17, 2, 5, 5,
  0, 0, 5, 2, 7, 53, 2, 11, 5, 2, 23, 5, 2, 11, 23,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem rows : ∀ u : Fin 29, ∀ v : Fin 15,
    checksRow 51286929 317812 15 28 2 divisors u.val v.val := by decide +kernel

private theorem ordinary : 317812 < Nat.fib 29 := by decide +kernel
private theorem square : 317812 < Nat.fib 15 ^ 2 := by decide +kernel

theorem witness_prime : Nat.Prime 50969117 := by
  apply prime_from_square_grid (side := 85) (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem unique_minimum_indices {i j : Nat} (hi : 1 < i) (hj : 1 < j)
    (price : cost i j = 317812) : i=28 ∧ j=2 :=
  unique_indices ordinary square rows hi hj price

theorem exact_budget (cap : Nat) : Budget 51286929 cap ↔ 317812 ≤ cap := by
  constructor
  · rintro ⟨p,i,j,prime,_,hi,hj,eligible,limit,sum⟩
    exact (lower_bound ordinary square rows prime hi hj eligible sum).trans limit
  · intro h
    refine ⟨50969117,28,2,witness_prime,⟨25484558,by decide⟩,by decide,by decide,
      Or.inl ⟨158905, by decide +kernel⟩,?_,by decide +kernel⟩
    exact le_trans (by decide +kernel : cost 28 2 ≤ 317812) h

#print axioms witness_prime
#print axioms unique_minimum_indices
#print axioms exact_budget
end A154258.OriginalPoint51286929
