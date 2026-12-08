import SeedResidues
namespace SeedCofactorRoots
open SeedResidues (base pure triple)
private theorem cubic_factor (a : Nat) : a^3 + 1 = (a*(a-1)+1)*(a+1) := by
  cases a with
  | zero => decide
  | succ b =>
    simp only [Nat.succ_sub_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add,
      Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

set_option exponentiation.threshold 800000

theorem pure_dvd : pure ∣ 53^262144 + 1 := by
    refine ⟨2, ?_⟩
    change base + 1 = pure * 2
    exact SeedResidues.pure_even.symm.trans (Nat.mul_comm 2 pure)

theorem triple_dvd : triple ∣ 53^786432 + 1 := by
    refine ⟨base + 1, ?_⟩
    have pow : (53 : Nat) ^ (2^18 * 3) = base^3 := by
      unfold base
      exact Nat.pow_mul 53 (2^18) 3
    exact (congrArg (fun t : Nat => t + 1) pow).trans (cubic_factor base)

end SeedCofactorRoots
