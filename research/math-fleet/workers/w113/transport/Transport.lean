import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace VegaTransport
variable {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A]

def form (a b : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if A i j then a i * b j else 0

lemma form_mono {a b c d : V → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hac : ∀ i, a i ≤ c i) (hbd : ∀ i, b i ≤ d i) :
    form A a b ≤ form A c d := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : A i j
  · simpa only [if_pos h] using mul_le_mul (hac i) (hbd j) (hb j) ((ha i).trans (hac i))
  · simp [h]

lemma form_bound (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    form A a b ≤ (∑ i, a i) * ∑ j, b j := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : A i j <;> simp [h, mul_nonneg (ha i) (hb j)]

lemma form_expand (a b : V → ℝ) :
    form A (a+b) (a+b) = form A a a + form A a b + form A b a + form A b b := by
  unfold form
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : A i j <;> simp [h, Pi.add_apply] <;> ring

/-- Transport a half-mass witness to a new capacity vector. The cost bound is
the excess of the old witness over the new capacities, summed coordinatewise. -/
theorem transfer (s v : V → ℝ) (hs : ∀ i, 0 ≤ s i) (hv : ∀ i, 0 ≤ v i)
    (hhalf : ∑ i, s i = 1/2) (hone : ∑ i, v i = 1) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      form A t t ≤ form A s s + ∑ i, max (s i-v i) 0 := by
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
  refine ⟨a+b, fun i => ⟨add_nonneg (a0 i) (b0 i), ?_⟩, ?_, ?_⟩
  · have hi : b i ≤ v i - a i := mul_le_of_le_one_left (sub_nonneg.mpr (av i)) hk1
    change a i + b i ≤ v i
    linarith
  · simpa only [Pi.add_apply, sum_add_distrib, bsum] using halg
  · have h1 := form_mono A a0 a0 as' as'
    have h2 := form_bound A a b a0 b0
    have h3 := form_bound A b a b0 a0
    have h4 := form_bound A b b b0 b0
    rw [bsum] at h2 h3 h4
    rw [form_expand]
    change _ ≤ form A s s + δ
    nlinarith [congrArg (fun x : ℝ => x * δ) halg, sq_nonneg δ]

end VegaTransport

#print axioms VegaTransport.transfer
