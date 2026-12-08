import Mathlib

namespace Erdos132.ConvexDigitBudget

/-- The pair budget permits at most k inner distances once every other inner
    value needs n+1 pairs and each group has at most 2k+1 sites. -/
theorem palette_cap {n k K E : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (groupBound : E ≤ k * n) (frequencyBound : (K - 1) * (n + 1) + 1 ≤ E) :
    K ≤ k := by
  by_contra! h
  have hkK : 0 ≤ K - 1 - k := by omega
  have hn' : 0 ≤ n + 1 := by omega
  nlinarith [mul_nonneg hkK hn']

/-- A group of size at most 2k-1 pays the bound from its total pair count.
    The two larger sizes use the diameter counts of their convex extremizers. -/
theorem local_ordinary_cap {k w D : ℤ} (hw : 0 ≤ w) (hsize : w ≤ 2 * k + 1)
    (hD : 0 ≤ D) (evenSize : w = 2 * k → k ≤ D)
    (oddSize : w = 2 * k + 1 → w ≤ D) :
    w * (w - 1) - 2 * D ≤ 2 * (k - 1) * w := by
  by_cases small : w ≤ 2 * k - 1
  · have hgap : 0 ≤ 2 * k - 1 - w := by omega
    nlinarith [mul_nonneg hw hgap]
  · have cases : w = 2 * k ∨ w = 2 * k + 1 := by omega
    rcases cases with he | ho
    · have h := evenSize he
      subst w
      nlinarith
    · have h := oddSize ho
      subst w
      nlinarith

/-- Aggregate the local caps, counting pairs twice to avoid division. -/
theorem incompatible_abundance {ι : Type*} (groups : Finset ι) (w D : ι → ℤ)
    {k : ℤ} (hk : 2 ≤ k)
    (localCap : ∀ i ∈ groups, w i * (w i - 1) - 2 * D i ≤ 2 * (k - 1) * w i)
    (allAbundant : 2 * (k - 1) * ((∑ i ∈ groups, w i) + 1) ≤
      ∑ i ∈ groups, (w i * (w i - 1) - 2 * D i)) : False := by
  have h := Finset.sum_le_sum localCap
  rw [← Finset.mul_sum] at h
  nlinarith

end Erdos132.ConvexDigitBudget

#print axioms Erdos132.ConvexDigitBudget.palette_cap
#print axioms Erdos132.ConvexDigitBudget.local_ordinary_cap
#print axioms Erdos132.ConvexDigitBudget.incompatible_abundance
