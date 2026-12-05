import FleetHelpers.PatternRigidity

namespace FleetHelpers.PatternRigidity

open Finset FleetHelpers.SimplexStationarity
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The union-bound deficit is nonnegative even when the hole relation is not symmetric. -/
theorem defect_nonneg (w : I → ℝ) (nn : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (f : I → I → I → ℝ) (g : I → I → ℝ)
    (cover : ∀ i j k, f i j k ≤ g i j+g i k+g j k) :
    0 ≤ 3*pairMean w g-moment f w w w := by
  rw [defect_identity w mass g f]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (nn i) (nn j)) (nn k)) (sub_nonneg.mpr (cover i j k))

/-- Rigidity survives averaging over the third block. The inequality is a
quantitative certificate for the single atom (u,v,u,c). -/
theorem averaged_gap (p : I → ℝ) (q : J → ℝ) (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pm : ∑ i, p i = 1) (qm : ∑ j, q j = 1)
    (f : I → I → I → ℝ) (g : J → I → I → ℝ) (sym : ∀ c i j, g c i j = g c j i)
    (gn : ∀ c i j, 0 ≤ g c i j) (cap : ∀ i j k, f i j k ≤ 1)
    (cover : ∀ c i j k, f i j k ≤ g c i j+g c i k+g c j k)
    (c : J) (u v : I) (hole : g c u v = 1) :
    q c*(p u)^2*p v ≤ 3*(∑ j, q j*pairMean p (g j))-moment f p p p := by
  let F := moment f p p p
  have positive (j : J) : 0 ≤ q j*(3*pairMean p (g j)-F) :=
    mul_nonneg (qn j) (defect_nonneg p pn pm f (g j) (cover j))
  have term := mul_le_mul_of_nonneg_left
    (repeated_pair_gap p pn pm f (g c) (sym c) (gn c) cap (cover c) u v hole) (qn c)
  calc
    _ = q c*((p u)^2*p v) := mul_assoc _ _ _
    _ ≤ q c*(3*pairMean p (g c)-F) := term
    _ ≤ ∑ j, q j*(3*pairMean p (g j)-F) := single_le_sum (fun j _ => positive j) (mem_univ c)
    _ = 3*(∑ j, q j*pairMean p (g j))-(∑ j, q j)*F := by
      rw [mul_sum,sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [qm,one_mul]

/-- At equality every positive-supported c sees every positive-supported pair uv. -/
theorem all_pairs_of_tight (p : I → ℝ) (q : J → ℝ) (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pm : ∑ i, p i = 1) (qm : ∑ j, q j = 1)
    (f : I → I → I → ℝ) (g : J → I → I → ℝ) (sym : ∀ c i j, g c i j = g c j i)
    (gn : ∀ c i j, 0 ≤ g c i j) (cap : ∀ i j k, f i j k ≤ 1)
    (cover : ∀ c i j k, f i j k ≤ g c i j+g c i k+g c j k)
    (tight : 3*(∑ j, q j*pairMean p (g j)) = moment f p p p)
    (c : J) (u v : I) (hc : 0 < q c) (hu : 0 < p u) (hv : 0 < p v) : g c u v ≠ 1 := by
  intro hole
  have loss := averaged_gap p q pn qn pm qm f g sym gn cap cover c u v hole
  rw [tight,sub_self] at loss
  exact (not_lt_of_ge loss) (mul_pos (mul_pos hc (pow_pos hu _)) hv)

#print axioms averaged_gap
#print axioms all_pairs_of_tight
end FleetHelpers.PatternRigidity
