import NativeAll999
import NarrowPartitionCounts

theorem PartitionPrimeData.certified_witness (n : Nat) (lo : 1 < n) (hi : n ≤ 1000) :
    ∃ k, 0 < k ∧ k ≤ n ∧ PartitionPrimeCertificate.ByDivisors
      (PartitionPrimeData.expression A239207Counts.pValue A239207Counts.qValue n k) :=
  PartitionPrimeNative.all999 n lo hi

theorem OMA.solution : OMA.R_oeis_a239207_R1.H1 := by
  intro n lo hi
  obtain ⟨hp,hq⟩ := A239207Counts.counts_correct n lo hi
  obtain ⟨k,hk,hb,prime⟩ := PartitionPrimeData.certified_witness n lo hi
  have hpw : (PartitionPrimeData.expression A239207Counts.pValue A239207Counts.qValue n k).Prime := Nat.prime_def.mpr prime
  exact ⟨k,hk,hb,by simpa only [OMA.S_oeis_a239207.r,hp,hq,PartitionPrimeData.expression] using hpw⟩
