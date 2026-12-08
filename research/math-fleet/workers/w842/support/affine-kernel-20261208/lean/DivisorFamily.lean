import DivisorExample

namespace Erickson.AffineDivisor

/-- The single table entry with a=1294, L=1349644 and maximal small divisor
4 handles 336,367 different positive gaps for each of 1,040 consecutive m. -/
theorem example_family {m k : Nat} (lo : 1349646 ≤ m) (hi : m ≤ 1350685)
    (hk : k < 336367) :
    ∃ b r : Nat, 1039 < b ∧ b ≤ 1039*1039 ∧ 0 < r ∧ r ≤ 1039+1 ∧
      m+(1292+1294*k) = 1+1294*b+r ∧
      ∀ x y z, x ≤ 1294 → y ≤ b → z ≤ r → (1039 < y → z = r) → 1+x*y+z ≠ m := by
  apply from_interval_general (a := 1294) (q := 1039) (L := 1349644) (d := 4)
    (by decide) (by decide) (by omega) lo hi (by decide) (by decide) (by decide)
  · change (1349644+(1292+1294*k))%1294 = 0
    omega
  · change 1292+1294*k ≤ 1395550530
    omega
  · change 1292+1294*k ≤ 435260189
    omega
  · exact max_divisor_example

end Erickson.AffineDivisor
#print axioms Erickson.AffineDivisor.example_family
