import ExactOffset

namespace A154258.OriginalPoint94478604
open A154258.ExactOffset

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def divisors : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 4783, 2, 2, 107, 2, 2, 29, 2, 2, 7, 2, 2, 37, 2,
  0, 0, 3, 0, 11, 3, 0, 3, 139, 0, 3, 3, 0, 3, 3, 0, 11,
  0, 0, 2, 257, 2, 2, 17, 2, 2, 5, 2, 2, 3, 2, 2, 23, 2,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 271, 2, 2, 3, 2,
  0, 0, 3, 0, 7, 3, 0, 3, 5, 0, 3, 3, 0, 3, 3, 0, 7727,
  0, 0, 2, 7, 2, 2, 11, 2, 2, 5, 2, 2, 5, 2, 2, 389, 2,
  0, 0, 2, 13, 2, 2, 2693, 2, 2, 11, 2, 2, 3, 2, 2, 31, 2,
  0, 0, 61, 0, 181, 5, 0, 17, 17, 0, 5, 7, 0, 7, 31, 0, 31,
  0, 0, 2, 5, 2, 2, 5, 2, 2, 9161, 2, 2, 397, 2, 2, 19, 2,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 13, 2, 2, 3, 2,
  0, 0, 271, 0, 3, 5, 0, 97, 3, 0, 5, 53, 0, 17, 293, 0, 3,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 5, 2, 2, 3, 2,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 17, 2, 2, 3, 2,
  0, 0, 17, 0, 5, 29, 0, 5, 31, 0, 503, 163, 0, 5, 5, 0, 5,
  0, 0, 2, 37, 2, 2, 31, 2, 2, 29, 2, 2, 3, 2, 2, 11, 2,
  0, 0, 2, 47, 2, 2, 11, 2, 2, 17, 2, 2, 7, 2, 2, 13, 2,
  0, 0, 11, 0, 7, 5, 0, 17, 11, 0, 5, 11, 0, 47, 421, 0, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 6841, 2, 2, 3, 0,
  0, 0, 2, 5, 2, 2, 5, 2, 2, 17, 2, 2, 3, 2, 2, 23, 0,
  0, 0, 3, 0, 41, 3, 0, 3, 13, 0, 3, 3, 0, 3, 3, 0, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 7, 2, 2, 3, 0,
  0, 0, 2, 7, 2, 2, 11, 2, 2, 19, 2, 2, 2617, 2, 2, 17, 0,
  0, 0, 5, 0, 3, 727, 0, 199, 3, 0, 2617, 5, 0, 23, 29, 0, 0,
  0, 0, 2, 5, 2, 2, 5, 2, 2, 4493, 2, 2, 97, 2, 2, 383, 0,
  0, 0, 2, 7, 2, 2, 113, 2, 2, 5, 2, 2, 5, 2, 2, 11, 0,
  0, 0, 3, 0, 11, 3, 0, 3, 5, 0, 3, 3, 0, 3, 3, 0, 0,
  0, 0, 2, 19, 2, 2, 13, 2, 2, 11, 2, 2, 3, 2, 2, 19, 0,
  0, 0, 2, 3, 2, 2, 3, 2, 2, 3, 2, 2, 281, 2, 2, 3, 0,
  0, 0, 3, 0, 5, 3, 0, 3, 151, 0, 3, 3, 0, 3, 3, 0, 0]

private theorem rows : ∀ u : Fin 31, ∀ v : Fin 17,
    checksRow 94478604 976753 17 18 16 divisors u.val v.val := by decide +kernel

private theorem ordinary : 976753 < Nat.fib 31 := by decide +kernel
private theorem square : 976753 < Nat.fib 17 ^ 2 := by decide +kernel

theorem witness_prime : Nat.Prime 93501851 := by
  apply prime_from_square_grid (side := 99) (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem unique_minimum_indices {i j : Nat} (hi : 1 < i) (hj : 1 < j)
    (price : cost i j = 976753) : i=18 ∧ j=16 :=
  unique_indices ordinary square rows hi hj price

theorem exact_budget (cap : Nat) : Budget 94478604 cap ↔ 976753 ≤ cap := by
  constructor
  · rintro ⟨p,i,j,prime,_,hi,hj,eligible,limit,sum⟩
    exact (lower_bound ordinary square rows prime hi hj eligible sum).trans limit
  · intro h
    refine ⟨93501851,18,16,witness_prime,⟨46750925,by decide⟩,by decide,by decide,
      Or.inr ⟨493, by decide +kernel⟩,?_,by decide +kernel⟩
    exact le_trans (by decide +kernel : cost 18 16 ≤ 976753) h

#print axioms witness_prime
#print axioms unique_minimum_indices
#print axioms exact_budget
end A154258.OriginalPoint94478604
