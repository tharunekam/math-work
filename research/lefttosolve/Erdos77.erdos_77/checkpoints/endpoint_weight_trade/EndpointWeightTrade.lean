import ConditionedSelection
import Mathlib.Tactic.Tauto

namespace Erdos77EndpointWeightTrade

open scoped BigOperators

/-- A nonnegative linear cost on finite endpoint degree vectors. -/
def endpointCost {S E : Type*} [Fintype E] (w : E → ℝ)
    (d : S → E → ℕ) (s : S) : ℝ :=
  ∑ e, w e * (d s e : ℝ)

theorem endpointCost_mono {S E : Type*} [Fintype E] (w : E → ℝ)
    (d : S → E → ℕ) (s t : S) (hw : ∀ e, 0 ≤ w e)
    (hd : ∀ e, d t e ≤ d s e) :
    endpointCost w d t ≤ endpointCost w d s := by
  classical
  unfold endpointCost
  apply Finset.sum_le_sum
  intro e _
  have h : (d t e : ℝ) ≤ (d s e : ℝ) := by exact_mod_cast (hd e)
  exact mul_le_mul_of_nonneg_left h (hw e)

/-- If every good feasible candidate has a bad feasible degree dominator,
there is a bad minimum for every nonnegative endpoint cost. -/
theorem bad_minimum_of_domination {S E : Type*} [Fintype E]
    (w : E → ℝ) (d : S → E → ℕ) (feasible good : S → Prop)
    (s : S) (hw : ∀ e, 0 ≤ w e) (hs : feasible s)
    (hmin : ∀ u, feasible u → endpointCost w d s ≤ endpointCost w d u)
    (hdom : ∀ u, feasible u → good u →
      ∃ t, feasible t ∧ ¬ good t ∧ ∀ e, d t e ≤ d u e) :
    ∃ t, feasible t ∧ ¬ good t ∧
      ∀ u, feasible u → endpointCost w d t ≤ endpointCost w d u := by
  classical
  by_cases hg : good s
  · obtain ⟨t, ht, hbad, hd⟩ := hdom s hs hg
    exact ⟨t, ht, hbad, fun u hu =>
      (endpointCost_mono w d s t hw hd).trans (hmin u hu)⟩
  · exact ⟨s, hs, hg, hmin⟩

/-- An alternating two-by-two trade preserves every additive endpoint cost. -/
theorem additive_switch (u₁ u₂ v₁ v₂ : ℝ) :
    (u₁ + v₁) + (u₂ + v₂) = (u₁ + v₂) + (u₂ + v₁) := by
  ring

/-- The ten-clause peeled residual, in variable order
(10,32,2,112,26,114,27,115,24). -/
def Hits0 (a b c d e f g h i : Prop) : Prop :=
  (c ∨ a) ∧ (e ∨ f) ∧ (g ∨ h) ∧ (i ∨ b) ∧ (d ∨ h)

def Avoid1 (a b c d e f g h i : Prop) : Prop :=
  ¬ (a ∧ b) ∧ ¬ (c ∧ d) ∧ ¬ i ∧ ¬ (e ∧ g) ∧ ¬ (f ∧ h)

def Hits1 (a b c d e f g h i : Prop) : Prop :=
  (a ∨ b) ∧ (c ∨ d) ∧ i ∧ (e ∨ g) ∧ (f ∨ h)

def Avoid0 (a b c d e f g h i : Prop) : Prop :=
  ¬ (c ∧ a) ∧ ¬ (e ∧ f) ∧ ¬ (g ∧ h) ∧ ¬ (i ∧ b) ∧ ¬ (d ∧ h)

theorem core_good0_unique (a b c d e f g h i : Prop) :
    (Hits0 a b c d e f g h i ∧ Avoid1 a b c d e f g h i) ↔
      (¬ a ∧ b ∧ c ∧ ¬ d ∧ e ∧ ¬ f ∧ ¬ g ∧ h ∧ ¬ i) := by
  unfold Hits0 Avoid1
  tauto

theorem core_good1_unique (a b c d e f g h i : Prop) :
    (Hits1 a b c d e f g h i ∧ Avoid0 a b c d e f g h i) ↔
      (a ∧ ¬ b ∧ ¬ c ∧ d ∧ ¬ e ∧ f ∧ g ∧ ¬ h ∧ i) := by
  unfold Hits1 Avoid0
  tauto

theorem core_bad0 :
    Hits0 True False False False True False False True True ∧
      ¬ Avoid1 True False False False True False False True True := by
  simp [Hits0, Avoid1]

theorem core_bad1 :
    Hits1 True False False True True False False True True ∧
      ¬ Avoid0 True False False True True False False True True := by
  simp [Hits1, Avoid0]

end Erdos77EndpointWeightTrade

#print axioms Erdos77EndpointWeightTrade.endpointCost_mono
#print axioms Erdos77EndpointWeightTrade.bad_minimum_of_domination
#print axioms Erdos77EndpointWeightTrade.additive_switch
#print axioms Erdos77EndpointWeightTrade.core_good0_unique
#print axioms Erdos77EndpointWeightTrade.core_good1_unique
#print axioms Erdos77EndpointWeightTrade.core_bad0
#print axioms Erdos77EndpointWeightTrade.core_bad1
