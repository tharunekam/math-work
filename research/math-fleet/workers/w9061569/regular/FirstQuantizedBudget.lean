import Mathlib

open scoped BigOperators

namespace Erdos552

/-- Gap at the first positive quantized surplus threshold. -/
theorem first_budget_gap_factor (u w : ℤ) :
    let t := 2*u*(u-1)
    let s := 1+t+t*(t-u)+u
    let Q := t*(t+1)+t*w^2+(2*(s-1)-2*t^2-3*t)*w
    2*Q-(t-2*w)*(t-2*w+2) =
      4*u+2*(t-2)*(w-u)*(w-u+1)-4*(u-2)*(w-u) := by
  dsimp
  ring

/-- Exact ordinary-high contribution to the restored supporting defect. -/
theorem first_budget_high_defect (p z eta : ℤ) :
    2*p*z*(z-eta)-(2*p-1)*z*(z-1) =
      z*(z-1)+2*p*z*(1-eta) := by ring

theorem first_budget_high_anomaly (p z eta : ℤ)
    (hp : 1 ≤ p) (hz : 1 ≤ z) (he : eta = 0 ∨ eta = 1)
    (hbad : z ≠ 1 ∨ eta ≠ 1) :
    2 ≤ z*(z-1)+2*p*z*(1-eta) := by
  rcases he with rfl | rfl
  · have h1 := mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z-1 by omega)
    have h2 := mul_nonneg (show 0 ≤ p-1 by omega) (show 0 ≤ z by omega)
    nlinarith only [h1,h2,hz]
  · have hz2 : 2 ≤ z := by rcases hbad with h | h <;> omega
    have h := mul_nonneg (show 0 ≤ z-2 by omega) (show 0 ≤ z+1 by omega)
    nlinarith only [h]

/-- One distinct uncovered endpoint per fan block is impossible if
the exceptional leave set is smaller than the fan. -/
theorem first_budget_fan_capacity {α β : Type*} [DecidableEq β]
    (s : Finset α) (l : Finset β) (f : α → β)
    (hi : Function.Injective f) (hl : ∀ x ∈ s, f x ∈ l) :
    s.card ≤ l.card := by
  classical
  have hsub : s.image f ⊆ l := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hl x hx
  calc
    s.card = (s.image f).card := (Finset.card_image_of_injective s hi).symm
    _ ≤ l.card := Finset.card_le_card hsub

/-- Exact overlap budget for original and leave incidence. -/
theorem first_budget_incidence_overlap {α : Type*} [DecidableEq α]
    (A L P E : Finset α) (hA : A ⊆ P) (hL : L ⊆ P)
    (hE : A ∩ L ⊆ E) :
    A.card + L.card ≤ P.card + E.card := by
  have hU : A ∪ L ⊆ P := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hA h
    · exact hL h
  have h1 := Finset.card_le_card hU
  have h2 := Finset.card_le_card hE
  have h3 := Finset.card_union_add_card_inter A L
  omega

theorem first_budget_moment_cancel (r u : ℤ) :
    let t := 2*r+2*u
    let b := 2*r+u
    let F := u
    let K := r+u
    (b-u+1)*F+2*r*(r+1)+2*u-t*K+u*(t-2) = 2*r+u := by
  dsimp
  ring

/-- Negative mass and positive quadratic defect use the SAME budget. -/
theorem first_budget_joint_defect (x : ℤ) :
    2*max (-x) 0 + ((max x 0)^2-max x 0) ≤ x*(x-1) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right (show -x ≤ 0 by omega), max_eq_left hx]
    nlinarith only []
  · rw [max_eq_left (show 0 ≤ -x by omega), max_eq_right (show x ≤ 0 by omega)]
    have h := mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x-1 by omega)
    nlinarith only [h]

theorem first_budget_joint_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    2*(∑ i ∈ s, max (-f i) 0) +
      (∑ i ∈ s, ((max (f i) 0)^2-max (f i) 0)) ≤
      ∑ i ∈ s, f i*(f i-1) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => first_budget_joint_defect (f i))

/-- Simultaneous use of positive and negative mass. -/
theorem first_budget_joint_upper (a S N H u T : ℤ)
    (ha : 1 ≤ a) (hN : 0 ≤ N) (hH : 0 ≤ H)
    (hdef : 2*N+H ≤ 2*u)
    (hT : T ≤ (a+1)*(S+N)+H) :
    T ≤ (a+1)*(S+u) := by
  have hNu : N ≤ u := by omega
  have h := mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ u-N by omega)
  nlinarith only [h,hdef,hT]

theorem first_budget_occupied_cap (r u M n : ℤ)
    (hr : 0 < r) (hsmall : 2*M*u+M^2 < r)
    (hrow : r*n ≤ (2*M-1)*r+2*M*u+M^2) :
    n ≤ 2*M := by
  by_contra h
  have hn : 0 ≤ n-2*M := by omega
  have hprod := mul_nonneg (show 0 ≤ r by omega) hn
  nlinarith only [hprod,hsmall,hrow]

/-- Below the required vacancy multiplicity, the row is too short. -/
theorem first_budget_vacancy_row_short (v n l0 la l1 deg : ℤ)
    (hv : 100 ≤ v) (hn : n ≤ v^2-1)
    (h0 : l0+la ≤ 16*v*v^2) (h1 : l1 ≤ (1+10*v)*v^2)
    (hd : deg = n+l0+la+l1)
    (hdeg : v^4-v^2-v ≤ deg) : False := by
  have hvs : 100*v ≤ v^2 := by
    have h := mul_nonneg (show 0 ≤ v by omega) (show 0 ≤ v-100 by omega)
    nlinarith only [h]
  have hbig : 26*v+4 ≤ v^2 := by nlinarith only [hvs,hv]
  have h2 := mul_nonneg (show 0 ≤ v^2 by positivity)
    (show 0 ≤ v^2-26*v-4 by omega)
  have h3 := mul_nonneg (show 0 ≤ v by omega) (show 0 ≤ v-1 by omega)
  nlinarith only [h2,h3,hn,h0,h1,hd,hdeg]

theorem first_budget_comparison (u k : ℤ) :
    let r := u^2-2*u
    (r+u)*(r+2*u+k)-u*(r+k)+r^2-k^2-
      (r+k+1)*(2*r+2*u) = 2*u-k*(k+u^2) := by
  dsimp
  ring

theorem first_budget_comparison_positive (u k : ℤ)
    (hu : 0 < u) (hk : k ≤ 0) (hklo : -u^2 ≤ k) :
    let r := u^2-2*u
    (r+k+1)*(2*r+2*u) <
      (r+u)*(r+2*u+k)-u*(r+k)+r^2-k^2 := by
  have h := mul_nonpos_of_nonpos_of_nonneg hk (show 0 ≤ k+u^2 by omega)
  dsimp
  nlinarith only [h,hu]

end Erdos552

#print axioms Erdos552.first_budget_gap_factor
#print axioms Erdos552.first_budget_high_defect
#print axioms Erdos552.first_budget_high_anomaly
#print axioms Erdos552.first_budget_fan_capacity
#print axioms Erdos552.first_budget_incidence_overlap
#print axioms Erdos552.first_budget_moment_cancel
#print axioms Erdos552.first_budget_joint_defect
#print axioms Erdos552.first_budget_joint_sum
#print axioms Erdos552.first_budget_joint_upper
#print axioms Erdos552.first_budget_occupied_cap
#print axioms Erdos552.first_budget_vacancy_row_short
#print axioms Erdos552.first_budget_comparison
#print axioms Erdos552.first_budget_comparison_positive
