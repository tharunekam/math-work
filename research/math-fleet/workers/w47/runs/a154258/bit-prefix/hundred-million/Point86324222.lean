import ExactOffset

namespace A154258.OriginalPoint86324222
open A154258.ExactOffset

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def divisors : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 5, 2, 2,
  0, 0, 37, 0, 3, 5, 0, 11, 3, 0, 5, 47, 0, 11, 823,
  0, 0, 2, 5, 2, 2, 5, 2, 2, 79, 2, 2, 7, 2, 2,
  0, 0, 2, 29, 2, 2, 131, 2, 2, 11, 2, 2, 3, 2, 2,
  0, 0, 29, 0, 3, 7, 0, 5, 3, 0, 17, 7, 0, 5, 5,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 31, 2, 2,
  0, 0, 2, 103, 2, 2, 167, 2, 2, 5, 2, 2, 5, 2, 2,
  0, 0, 3, 0, 73, 3, 0, 3, 31, 0, 3, 3, 0, 3, 3,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 211, 2, 2,
  0, 0, 2, 23, 2, 2, 13, 2, 2, 13, 2, 2, 3, 2, 2,
  0, 0, 7, 0, 13, 3203, 0, 7, 17, 0, 7, 17, 0, 653, 7,
  0, 0, 2, 5, 2, 2, 5, 2, 2, 19, 2, 2, 3, 2, 2,
  0, 0, 2, 17, 2, 2, 157, 2, 2, 2393, 2, 2, 3, 2, 2,
  0, 0, 3, 0, 17, 3, 0, 3, 11, 0, 3, 3, 0, 3, 3,
  0, 0, 2, 43, 2, 2, 11, 2, 2, 89, 2, 2, 41, 2, 2,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 1129, 2, 2,
  0, 0, 3, 0, 37, 3, 0, 3, 29, 0, 3, 3, 0, 3, 3,
  0, 0, 2, 29, 2, 2, 9239, 2, 2, 5, 2, 2, 3, 2, 2,
  0, 0, 2, 1187, 2, 2, 2621, 2, 2, 37, 2, 2, 7, 2, 2,
  0, 0, 5, 0, 3, 29, 0, 439, 3, 0, 3167, 5, 0, 1129, 17,
  0, 0, 2, 7, 2, 2, 877, 2, 2, 5, 2, 2, 3, 2, 2,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 31, 2, 2,
  0, 0, 23, 0, 5, 11, 0, 5, 263, 0, 31, 139, 0, 5, 5,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 11, 2, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 4021, 2, 0,
  0, 0, 3593, 0, 3, 19, 0, 5, 3, 0, 13, 0, 0, 0, 0]

private theorem rows : ∀ u : Fin 28, ∀ v : Fin 15,
    checksRow 86324222 204339 15 27 11 divisors u.val v.val := by decide +kernel

private theorem ordinary : 204339 < Nat.fib 28 := by decide +kernel
private theorem square : 204339 < Nat.fib 15 ^ 2 := by decide +kernel

theorem witness_prime : Nat.Prime 86119883 := by
  apply prime_from_square_grid (side := 97) (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem unique_minimum_indices {i j : Nat} (hi : 1 < i) (hj : 1 < j)
    (price : cost i j = 204339) : i=27 ∧ j=11 :=
  unique_indices ordinary square rows hi hj price

theorem exact_budget (cap : Nat) : Budget 86324222 cap ↔ 204339 ≤ cap := by
  constructor
  · rintro ⟨p,i,j,prime,_,hi,hj,eligible,limit,sum⟩
    exact (lower_bound ordinary square rows prime hi hj eligible sum).trans limit
  · intro h
    refine ⟨86119883,27,11,witness_prime,⟨43059941,by decide⟩,by decide,by decide,
      Or.inr ⟨44, by decide +kernel⟩,?_,by decide +kernel⟩
    exact le_trans (by decide +kernel : cost 27 11 ≤ 204339) h

#print axioms witness_prime
#print axioms unique_minimum_indices
#print axioms exact_budget
end A154258.OriginalPoint86324222
