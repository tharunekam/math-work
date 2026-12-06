import TriangleHalfIncrement
import QuadraticHalfTransport
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Finset

namespace VegaTransport
variable {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A]

/-- Triangle-free neighborhood independence removes the full square of the
lost mass from the unordered small-radius transfer estimate. -/
theorem triangle_half_transfer (sym : ∀ i j, A i j ↔ A j i)
    (free : ∀ i j k, A i j → A i k → ¬A j k)
    (w s v : V → ℝ) (hs : ∀ i, 0 ≤ s i) (hcap : ∀ i, s i ≤ w i)
    (hv : ∀ i, 0 ≤ v i) (hw1 : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1)
    (hs1 : ∑ i, s i = 1/2) (r : ℝ) (dist : (∑ i, |w i-v i|) ≤ r) (small : r ≤ 1/2) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      form A t t / 2 ≤ form A s s / 2 + r/4 - r^2/4 := by
  obtain ⟨a,b,a0,as',b0,box,mass,splitmass,deficit⟩ := half_fill_parts s v hs hv hs1 hv1
  let d := ∑ i, b i
  have upper : d ≤ r/2 := by
    have h := deficit_le_half_l1 w v s hcap hw1 hv1
    change (∑ i, b i) ≤ r/2
    linarith only [h,deficit,dist]
  have little : (∑ i, b i) ≤ ∑ i, a i := by
    change (∑ i, b i) ≤ r/2 at upper
    linarith only [splitmass,upper,small]
  have inc := triangle_increment A sym free a b a0 b0 little
  have mono := form_mono A a0 a0 as' as'
  have resta : (∑ i, a i) = 1/2-d := by change (∑ i, a i) = 1/2 - ∑ i, b i; linarith only [splitmass]
  change form A a b + form A b a + form A b b ≤ 2*(∑ i, a i)*d at inc
  rw [resta] at inc
  have curve := mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ 1/2-r/2-d by linarith only [upper,small])
  refine ⟨a+b,box,mass,?_⟩
  rw [form_expand]
  nlinarith only [inc,mono,curve]

theorem triangle_enlarged_budgets (sym : ∀ i j, A i j ↔ A j i)
    (free : ∀ i j k, A i j → A i k → ¬A j k)
    (w s v : V → ℝ) (hs : ∀ i, 0 ≤ s i) (hcap : ∀ i, s i ≤ w i)
    (hv : ∀ i, 0 ≤ v i) (hw1 : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1)
    (hs1 : ∑ i, s i = 1/2)
    (witness :
      (form A s s / 2 ≤ 1/82 ∧ (∑ i, |w i-v i|) ≤ 32/993) ∨
      (form A s s / 2 ≤ 15/992 ∧ (∑ i, |w i-v i|) ≤ 121/6079) ∨
      (form A s s / 2 ≤ 1/112 ∧ (∑ i, |w i-v i|) ≤ 31/669)) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      form A t t / 2 ≤ 1/50 := by
  have generic (r c : ℝ) (hc : form A s s / 2 ≤ c) (d : (∑ i, |w i-v i|) ≤ r)
      (small : r ≤ 1/2) (budget : c+r/4-r^2/4 ≤ 1/50) :
      ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
        form A t t / 2 ≤ 1/50 := by
    obtain ⟨t,box,mass,ineq⟩ := triangle_half_transfer A sym free w s v hs hcap hv hw1 hv1 hs1 r d small
    exact ⟨t,box,mass,by linarith only [ineq,hc,budget]⟩
  rcases witness with ⟨hc,d⟩ | ⟨hc,d⟩ | ⟨hc,d⟩
  · exact generic (32/993) (1/82) hc d (by norm_num) (by norm_num)
  · exact generic (121/6079) (15/992) hc d (by norm_num) (by norm_num)
  · exact generic (31/669) (1/112) hc d (by norm_num) (by norm_num)
end VegaTransport
#print axioms VegaTransport.triangle_half_transfer
#print axioms VegaTransport.triangle_enlarged_budgets
