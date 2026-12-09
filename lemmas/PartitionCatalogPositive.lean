module
prelude

public import PartitionPositiveCatalog

public section

namespace PartitionTailProgression

theorem catalog_counts_strict (n : Nat) (hn : 1 < n) :
    0 < OMA.S_oeis_a239207.q n ∧ OMA.S_oeis_a239207.q n < OMA.S_oeis_a239207.pt n :=
  partition_counts_strict n hn

theorem catalog_modulus_pos (n : Nat) (hn : 1 < n) :
    0 < OMA.S_oeis_a239207.pt n * OMA.S_oeis_a239207.q n *
      (OMA.S_oeis_a239207.pt n - OMA.S_oeis_a239207.q n) :=
  partition_modulus_pos n hn

end PartitionTailProgression
