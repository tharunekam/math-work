import Mathlib

open scoped BigOperators

namespace Erdos552

theorem near_bipartite_finite_lattice {ι : Type*}
    (F : Finset ι) (x : ι → ℝ) (c k v : ℝ)
    (hc : 0 < (F.card : ℝ))
    (hm : ∑ i ∈ F, (x i-c) = 0)
    (hv : ∑ i ∈ F, (x i-c)^2 = (F.card:ℝ)*v)
    (hx : ∀ i ∈ F, 0 ≤ (x i-k)*(x i-k-2)) :
    (c-k)*(k+2-c) ≤ v := by
  have hsum : 0 ≤ ∑ i ∈ F, (x i-k)*(x i-k-2) :=
    Finset.sum_nonneg hx
  have heq : (∑ i ∈ F, (x i-k)*(x i-k-2)) =
      (∑ i ∈ F, (x i-c)^2) +
        2*(c-k-1)*(∑ i ∈ F, (x i-c)) +
        (F.card:ℝ)*(c-k)*(c-k-2) := by
    calc
      _ = ∑ i ∈ F, ((x i-c)^2+2*(c-k-1)*(x i-c)+(c-k)*(c-k-2)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
        simp only [Finset.sum_const,nsmul_eq_mul]
        ring
  rw [heq,hm,hv] at hsum
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) hc
  nlinarith only [hsum,hp]

theorem near_bipartite_balance_budget (r m eps u ep : ℝ)
    (h : r*|m| ≤ eps+u) (he : ep ≤ eps+r*|m|) :
    ep ≤ 2*eps+u := by
  linarith only [h,he]

theorem near_bipartite_surplus_mean {ι : Type*}
    (F : Finset ι) (t : ι → ℕ) :
    (∑ i ∈ F, (t i:ℝ)) ≤ ∑ i ∈ F, (t i:ℝ)^2 := by
  apply Finset.sum_le_sum
  intro i hi
  by_cases hz : t i=0
  · simp [hz]
  · have ht : (1:ℝ) ≤ (t i:ℝ) := by
      exact_mod_cast (show 1 ≤ t i by omega)
    have h := mul_nonneg (show 0 ≤ (t i:ℝ) by positivity) (sub_nonneg.mpr ht)
    nlinarith only [h]

theorem near_bipartite_corrected_square (M a ast q s u mu v : ℝ)
    (ha : |a| ≤ s) (hc : |a-ast| ≤ mu)
    (hq1 : |ast-q| ≤ 1) (hqv : |ast-q| ≤ v)
    (hlo : 0 ≤ M-a^2) (hhi : M-a^2 ≤ u) :
    |M-q^2| ≤ u+(2*s+mu+1)*(mu+v) := by
  have ha' := abs_le.mp ha
  have hc' := abs_le.mp hc
  have hq1' := abs_le.mp hq1
  have hqv' := abs_le.mp hqv
  have hd : |a-q| ≤ mu+v := by
    apply abs_le.mpr
    constructor <;> linarith only [hc'.1,hc'.2,hqv'.1,hqv'.2]
  have hs : |a+q| ≤ 2*s+mu+1 := by
    apply abs_le.mpr
    constructor <;> linarith only [ha'.1,ha'.2,hc'.1,hc'.2,hq1'.1,hq1'.2]
  have hp := mul_le_mul hd hs (abs_nonneg _) (le_trans (abs_nonneg _) hd)
  have hx : |a^2-q^2| ≤ (2*s+mu+1)*(mu+v) := by
    rw [show a^2-q^2=(a-q)*(a+q) by ring,abs_mul]
    simpa only [mul_comm] using hp
  have hx' := abs_le.mp hx
  apply abs_le.mpr
  constructor <;> linarith only [hlo,hhi,hx'.1,hx'.2]

end Erdos552

#print axioms Erdos552.near_bipartite_finite_lattice
#print axioms Erdos552.near_bipartite_balance_budget
#print axioms Erdos552.near_bipartite_surplus_mean
#print axioms Erdos552.near_bipartite_corrected_square
