import NativeAll999
import PrimeCertificate

namespace PartitionPrimeNative
open A239207Counts

theorem all999Prime (n : Nat) (lo : 1 < n) (hi : n ≤ 1000) :
    ∃ k, 0 < k ∧ k ≤ n ∧ (k * pValue n * qValue n * (pValue n - qValue n) - 1).Prime := by
  obtain ⟨k, hk, hb, hp⟩ := all999 n lo hi
  exact ⟨k, hk, hb, Nat.prime_def.mpr hp⟩

end PartitionPrimeNative

#print axioms PartitionPrimeNative.all999Prime
