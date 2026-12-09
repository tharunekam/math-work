module
prelude

public import CatalogR
public import PartitionTailDirichlet

public section
namespace PartitionTailProgression

/-- The exact A239207 predicate has arbitrarily large prime-producing multipliers for every n > 1. -/
theorem catalog_unbounded_partition_prime_multiplier (n : Nat) (hn : 1 < n) (B : Nat) :
    ∃ k : Nat, B < k ∧
      Nat.Prime (k * OMA.S_oeis_a239207.pt n * OMA.S_oeis_a239207.q n *
        OMA.S_oeis_a239207.r n - 1) := by
  simpa only [OMA.S_oeis_a239207.r, Nat.mul_assoc] using
    arbitrarily_large_prime_multiplier _ (catalog_modulus_pos n hn) B

end PartitionTailProgression
