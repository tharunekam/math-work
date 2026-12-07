import W854WeightedRanks
import W854CheckedSlope19

/-! Reuse only positive rank equalities already present in the original stock-accepted
slope-19 source, Git blob 4116a25e8b325170e6470d49e44827119d24b8a8. -/
open scoped BigOperators

namespace W854.OriginalCover

theorem slope_thirteen {m : ℕ} (hm : 0 < m) : Nat.primeCounting (argument 13 m) < m := by
  by_contra! possible
  by_cases zero : argument 13 m = 0
  · simp [zero] at possible
    omega
  have arg : argument 13 m + 20868473 = 13*(m+1322164) := by
    unfold argument at zero ⊢
    omega
  have l := power_upper (argument 13 m) 22
  have h := power_upper (argument 13 m) 27
  have sl : (∑ i ∈ Finset.range 22, upper30030 (2^(i+1)-1)) = 1851254 := by decide +kernel
  have sh : (∑ i ∈ Finset.range 27, upper30030 (2^(i+1)-1)) = 51865729 := by decide +kernel
  rw [sl] at l
  rw [sh] at h
  have low : 1377357 ≤ m := by omega
  have high : m ≤ 44505047 := by omega
  have excluded {X M : ℕ} (rank : Nat.primeCounting' X = M)
      (larger : M < m) (before : argument 13 m < X) : False := by
    have u := Nat.monotone_primeCounting' (show argument 13 m+1 ≤ X by omega)
    change Nat.primeCounting (argument 13 m) ≤ Nat.primeCounting' X at u
    rw [rank] at u
    omega
  by_cases c3 : m ≤ 1576905
  · exact excluded W854.LastRank19.rank3 (by omega) (by omega)
  by_cases c4 : m ≤ 2189348
  · exact excluded W854.LastRank19.rank4 (by omega) (by omega)
  by_cases c5 : m ≤ 2880244
  · exact excluded W854.LastRank19.rank5 (by omega) (by omega)
  by_cases c6 : m ≤ 3643982
  · exact excluded W854.LastRank19.rank6 (by omega) (by omega)
  by_cases c7 : m ≤ 4474281
  · exact excluded W854.LastRank19.rank7 (by omega) (by omega)
  by_cases c8 : m ≤ 5365096
  · exact excluded W854.LastRank19.rank8 (by omega) (by omega)
  by_cases c10 : m ≤ 7302191
  · exact excluded W854.LastRank19.rank10 (by omega) (by omega)
  by_cases c12 : m ≤ 9401336
  · exact excluded W854.LastRank19.rank12 (by omega) (by omega)
  by_cases c15 : m ≤ 12737432
  · exact excluded W854.LastRank19.rank15 (by omega) (by omega)
  by_cases c19 : m ≤ 17284288
  · exact excluded W854.LastRank19.rank19 (by omega) (by omega)
  by_cases c26 : m ≤ 24728658
  · exact excluded W854.LastRank19.rank26 (by omega) (by omega)
  by_cases c41 : m ≤ 36016334
  · exact excluded W854.LastRank19.rank41 (by omega) (by omega)
  exact excluded W854.LastRank19.rank231 (by omega) (by omega)

theorem lower_thirteen {k m : ℕ} (hk : k ≤ 13) (hm : 0 < m) :
    Nat.primeCounting (argument k m) < m := by
  have le := Nat.mul_le_mul_right (m+1322164) hk
  exact (Nat.monotone_primeCounting (Nat.sub_le_sub_right le 20868473)).trans_lt (slope_thirteen hm)

end W854.OriginalCover

#print axioms W854.OriginalCover.slope_thirteen
#print axioms W854.OriginalCover.lower_thirteen
