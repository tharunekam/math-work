import DyadicEnvelope

/-! A fixed 2048-position witness already exceeds the required count on row 2080. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates.Prefix2048

/-- Elements of search/certificates/horizon-2048.json. -/
def frozenSet : Finset ℕ := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
    14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,
    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43, 76,
    77, 83, 103, 105, 107, 124, 126, 128, 135, 154, 156, 162, 167, 176,
    178, 179, 180, 186, 206, 207, 217, 224, 228, 229, 243, 244, 256, 257,
    272, 273, 276, 284, 289, 310, 314, 316, 318, 325, 341, 353, 355, 356,
    376, 385, 389, 402, 409, 411, 432, 440, 446, 449, 473, 487, 491, 497,
    508, 520, 522, 533, 540, 543, 566, 567, 570, 585, 590, 603, 614, 621,
    629, 648, 651, 666, 671, 677, 705, 706, 711, 724, 740, 745, 761, 767,
    784, 786, 791, 809, 826, 833, 842, 851, 859, 877, 896, 902, 928, 931,
    943, 965, 980, 982, 1009, 1017, 1019, 1025, 1041, 1047, 1055, 1071, 1080, 1087,
    1094, 1106, 1110, 1127, 1140, 1141, 1153, 1162, 1166, 1187, 1205, 1221, 1225, 1227,
    1254, 1267, 1274, 1282, 1296, 1309, 1310, 1332, 1339, 1365, 1368, 1399, 1404, 1417,
    1418, 1443, 1451, 1468, 1487, 1501, 1524, 1543, 1553, 1557, 1604, 1606, 1631, 1640,
    1643, 1663, 1687, 1694, 1709, 1724, 1749, 1763, 1772, 1796, 1808, 1813, 1842, 1846,
    1886, 1900, 1919, 1926, 1954, 1960, 1990, 1992, 2025, 2041, 2045] : List ℕ).toFinset

private def hits : Finset (ℕ × ℕ) :=
  ([35, 39, 126, 154, 180, 272, 284, 356, 440, 449, 629, 784,
    826, 859, 1009, 1025, 1055, 1071, 1221, 1254, 1296, 1451, 1631, 1640,
    1724, 1796, 1808, 1900, 1926, 1954, 2041, 2045] : List ℕ).toFinset.image fun i => (i, 2080-i)

private theorem hit_card : hits.card = 32 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem hit_data : ∀ p ∈ hits,
    p.1 + p.2 = 2080 ∧ p.1 ∈ frozenSet ∧ p.2 ∈ frozenSet := by decide +kernel

/-- Every extension of this specific finite witness exceeds the upper bound
on row 2080. At least one old membership must change. -/
theorem cannot_extend (A : Set ℕ) (h : (frozenSet : Set ℕ) ⊆ A) :
    ¬ Erdos66Certificates.dyadicRow 2080 (sumRep A 2080) := by
  classical
  have hlow : 32 ≤ sumRep A 2080 := by
    rw [sumRep_def, ← hit_card]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hs, hx, hy⟩ := hit_data p hp
    exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hs, h hx, h hy⟩
  intro ok
  have hu := ok.2
  have hlevel : Nat.log 2 (2080 + 1) = 11 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by decide +kernel) (by decide +kernel)
  have hsqrt : Nat.sqrt (11 - 1) = 3 := by decide +kernel
  rw [hlevel, hsqrt] at hu
  omega

end Erdos66Certificates.Prefix2048

#print axioms Erdos66Certificates.Prefix2048.cannot_extend
