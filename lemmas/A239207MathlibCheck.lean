module
prelude

public import A239207MathlibEndpoints
public import A239207TailPublic

public section

namespace A239207Tail

theorem counts_correct (n : Nat) (lower : 1001 ≤ n) (upper : n ≤ 1016) :
    OMA.S_oeis_a239207.pt n = pValue n ∧ OMA.S_oeis_a239207.q n = qValue n :=
  specialize_original OMA.S_oeis_a239207.pt OMA.S_oeis_a239207.q
    A239207Counts.partitionCount_eq_fast A239207Counts.strictPartitionCount_eq_packed
    n lower upper


theorem mathlib_counts_correct (n : Nat) (lower : 1001 ≤ n) (upper : n ≤ 1016) :
    @Fintype.card (Nat.Partition n) (Nat.Partition.instFintype n) = pValue n ∧
    @Finset.card (Nat.Partition n) (Nat.Partition.distincts n) = qValue n :=
  counts_correct n lower upper

end A239207Tail
