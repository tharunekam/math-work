import AnchorRadius
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Finset

namespace VegaTransport
variable {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A]

/-- Explicit clipped and replenished vectors. This construction does not depend on the graph. -/
theorem half_fill_parts (s v : V → ℝ) (hs : ∀ i, 0 ≤ s i) (hv : ∀ i, 0 ≤ v i)
    (hhalf : ∑ i, s i = 1/2) (hone : ∑ i, v i = 1) :
    ∃ a b : V → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ s i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ i, 0 ≤ (a+b) i ∧ (a+b) i ≤ v i) ∧ (∑ i, (a+b) i) = 1/2 ∧
      (∑ i, a i) + (∑ i, b i) = 1/2 ∧ (∑ i, b i) = ∑ i, max (s i-v i) 0 := by
  classical
  let a := fun i => min (s i) (v i)
  let δ := ∑ i, max (s i-v i) 0
  have a0 : ∀ i, 0 ≤ a i := fun i => le_min (hs i) (hv i)
  have as' : ∀ i, a i ≤ s i := fun i => min_le_left _ _
  have av : ∀ i, a i ≤ v i := fun i => min_le_right _ _
  have hδ : 0 ≤ δ := sum_nonneg fun i _ => le_max_right _ _
  have halg : (∑ i, a i) + δ = 1/2 := by
    change (∑ i, a i) + (∑ i, max (s i - v i) 0) = 1/2
    rw [← hhalf, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change min (s i) (v i) + max (s i-v i) 0 = s i
    rcases le_total (s i) (v i) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  let k := δ / (1/2+δ)
  have hp : (0:ℝ) < 1/2+δ := by linarith
  have hk : 0 ≤ k := div_nonneg hδ hp.le
  have hk1 : k ≤ 1 := (div_le_one hp).2 (by linarith)
  let b := fun i => k * (v i-a i)
  have b0 : ∀ i, 0 ≤ b i := fun i => mul_nonneg hk (sub_nonneg.mpr (av i))
  have bsum : (∑ i, b i) = δ := by
    change (∑ i, k*(v i-a i)) = δ
    rw [← mul_sum, sum_sub_distrib, hone]
    have hh : 1 - ∑ i, a i = 1/2 + δ := by linarith
    rw [hh]
    exact div_mul_cancel₀ _ hp.ne'
  refine ⟨a,b,a0,as',b0,fun i => ⟨add_nonneg (a0 i) (b0 i),?_⟩,?_,?_,bsum⟩
  · have hi : b i ≤ v i - a i := mul_le_of_le_one_left (sub_nonneg.mpr (av i)) hk1
    change a i + b i ≤ v i
    linarith
  · simpa only [Pi.add_apply, sum_add_distrib, bsum] using halg
  · simpa only [bsum] using halg

/-- If clipping a half selector loses mass δ, the ordered cost increment is
at most δ−δ². The proof retains the quadratic term in the original transfer. -/
theorem transfer_deficit_quadratic (s v : V → ℝ) (hs : ∀ i, 0 ≤ s i) (hv : ∀ i, 0 ≤ v i)
    (hhalf : ∑ i, s i = 1/2) (hone : ∑ i, v i = 1) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      form A t t ≤ form A s s + (∑ i, max (s i-v i) 0) - (∑ i, max (s i-v i) 0)^2 := by
  obtain ⟨a,b,a0,as',b0,box,mass,splitmass,loss⟩ := half_fill_parts s v hs hv hhalf hone
  have mono := form_mono A a0 a0 as' as'
  have ab := form_bound A a b a0 b0
  have ba := form_bound A b a b0 a0
  have bb := form_bound A b b b0 b0
  refine ⟨a+b,box,mass,?_⟩
  rw [form_expand,← loss]
  nlinarith only [mono,ab,ba,bb,congrArg (fun x : ℝ => x * (∑ i, b i)) splitmass]

/-- Transfer to any normalized capacity vector in an L¹ ball of radius at most one. -/
theorem transfer_half_quadratic (w s v : V → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hcap : ∀ i, s i ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1) (hs1 : ∑ i, s i = 1 / 2)
    (r : ℝ) (dist : (∑ i, |w i-v i|) ≤ r) (small : r ≤ 1) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1 / 2 ∧
      form A t t / 2 ≤ form A s s / 2 + r/4 - r^2/8 := by
  let δ := ∑ i, max (s i-v i) 0
  have bound : δ ≤ r/2 := by
    have h := deficit_le_half_l1 w v s hcap hw1 hv1
    change (∑ i, max (s i-v i) 0) ≤ r / 2
    linarith only [h, dist]
  have pos : 0 ≤ 1-r/2-δ := by linarith only [bound,small]
  have curve := mul_nonneg (sub_nonneg.mpr bound) pos
  obtain ⟨t,box,mass,ineq⟩ := transfer_deficit_quadratic A s v hs hv hs1 hv1
  change form A t t ≤ form A s s + δ - δ^2 at ineq
  exact ⟨t,box,mass,by nlinarith only [ineq,curve]⟩

/-- A witness with linear radius a also works at r satisfying r(1−a/2)=a. -/
theorem rational_radius_gain (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (relation : r*(1-a/2)=a) : r/4-r^2/8 ≤ a/4 := by
  have ar : a ≤ r := by nlinarith only [relation,mul_nonneg ha hr]
  nlinarith only [relation,mul_nonneg hr (sub_nonneg.mpr ar)]

/-- Three exact increasing radii for the registered five-cycle witnesses. -/
theorem enlarged_cycle_budgets (w s v : V → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hcap : ∀ i, s i ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1) (hs1 : ∑ i, s i = 1 / 2)
    (witness :
      (form A s s / 2 ≤ 1/82 ∧ (∑ i, |w i-v i|) ≤ 32/1009) ∨
      (form A s s / 2 ≤ 15/992 ∧ (∑ i, |w i-v i|) ≤ 242/12279) ∨
      (form A s s / 2 ≤ 1/112 ∧ (∑ i, |w i-v i|) ≤ 62/1369)) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      form A t t / 2 ≤ 1/50 := by
  have general (r c : ℝ) (hc : form A s s / 2 ≤ c) (d : (∑ i, |w i-v i|) ≤ r)
      (small : r ≤ 1) (budget : c+r/4-r^2/8 ≤ 1/50) :
      ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
        form A t t / 2 ≤ 1/50 := by
    obtain ⟨t,box,mass,ineq⟩ := transfer_half_quadratic A w s v hs hcap hv hw1 hv1 hs1 r d small
    exact ⟨t,box,mass,by linarith only [ineq,hc,budget]⟩
  rcases witness with ⟨hc,d⟩ | ⟨hc,d⟩ | ⟨hc,d⟩
  · exact general (32/1009) (1/82) hc d (by norm_num) (by norm_num)
  · exact general (242/12279) (15/992) hc d (by norm_num) (by norm_num)
  · exact general (62/1369) (1/112) hc d (by norm_num) (by norm_num)

end VegaTransport
#print axioms VegaTransport.half_fill_parts
#print axioms VegaTransport.transfer_deficit_quadratic
#print axioms VegaTransport.transfer_half_quadratic
#print axioms VegaTransport.rational_radius_gain
#print axioms VegaTransport.enlarged_cycle_budgets
