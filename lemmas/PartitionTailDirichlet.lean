module
prelude

public import DirichletOriginal

public section
namespace PartitionTailProgression

/-- Every positive modulus has arbitrarily large multipliers that give a prime one below its multiple. -/
theorem arbitrarily_large_prime_multiplier (m : Nat) (hm : 0 < m) (B : Nat) :
    ∃ k : Nat, B < k ∧ Nat.Prime (k * m - 1) :=
  negative_residue_multipliers Nat.Prime
    (fun N q a hq ha => Nat.forall_exists_prime_gt_and_modEq N (q := q) (a := a) hq ha)
    m hm B

end PartitionTailProgression
