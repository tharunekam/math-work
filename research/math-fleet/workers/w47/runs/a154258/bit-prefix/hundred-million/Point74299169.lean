import ExactOffset

namespace A154258.OriginalPoint74299169
open A154258.ExactOffset

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def divisors : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 2, 11, 3, 2, 3, 337, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 5, 2, 31, 7, 2, 37, 5, 2, 23, 5, 2, 7, 23,
  0, 0, 17, 2, 3, 19, 2, 5, 3, 2, 3691, 13, 2, 5, 5,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 13, 3, 2, 3, 5, 2, 3, 3, 2, 3, 3,
  0, 0, 13, 2, 19, 2141, 2, 2347, 7, 2, 11, 37, 2, 13, 19,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 5, 3, 2, 3, 727, 2, 3, 3, 2, 3, 3,
  0, 0, 733, 2, 3, 5, 2, 19, 3, 2, 5, 19, 2, 6733, 11,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 5, 2, 3, 19, 2, 107, 3, 2, 23, 5, 2, 19, 23,
  0, 0, 7, 2, 3, 107, 2, 7, 3, 2, 7, 173, 2, 61, 7,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 487, 2, 271, 79, 2, 73, 7, 2, 41, 1033, 2, 61, 61,
  0, 0, 3, 2, 349, 3, 2, 3, 167, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 13, 2, 3, 137, 2, 2063, 3, 2, 113, 29, 2, 13, 11,
  0, 0, 29, 2, 5, 7, 2, 5, 113, 2, 23, 7, 2, 5, 5,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 263, 2, 3, 107, 2, 643, 3, 2, 401, 13, 2, 839, 11,
  0, 0, 3, 2, 43, 3, 2, 3, 277, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2,
  0, 0, 3, 2, 5, 3, 2, 3, 31, 2, 3, 3, 2, 3, 3,
  0, 0, 3, 2, 19, 3, 2, 3, 5, 2, 3, 3, 2, 3, 3,
  0, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0,
  0, 0, 2659, 2, 13, 67, 2, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem rows : ∀ u : Fin 29, ∀ v : Fin 15,
    checksRow 74299169 317980 15 28 7 divisors u.val v.val := by decide +kernel

private theorem ordinary : 317980 < Nat.fib 29 := by decide +kernel
private theorem square : 317980 < Nat.fib 15 ^ 2 := by decide +kernel

theorem witness_prime : Nat.Prime 73981189 := by
  apply prime_from_square_grid (side := 93) (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem unique_minimum_indices {i j : Nat} (hi : 1 < i) (hj : 1 < j)
    (price : cost i j = 317980) : i=28 ∧ j=7 :=
  unique_indices ordinary square rows hi hj price

theorem exact_budget (cap : Nat) : Budget 74299169 cap ↔ 317980 ≤ cap := by
  constructor
  · rintro ⟨p,i,j,prime,_,hi,hj,eligible,limit,sum⟩
    exact (lower_bound ordinary square rows prime hi hj eligible sum).trans limit
  · intro h
    refine ⟨73981189,28,7,witness_prime,⟨36990594,by decide⟩,by decide,by decide,
      Or.inl ⟨158905, by decide +kernel⟩,?_,by decide +kernel⟩
    exact le_trans (by decide +kernel : cost 28 7 ≤ 317980) h

#print axioms witness_prime
#print axioms unique_minimum_indices
#print axioms exact_budget
end A154258.OriginalPoint74299169
