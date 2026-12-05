import Mathlib

namespace W390Iteration

universe u

/-- A sequence of exactly `k` permitted transitions, with the invariant at every vertex. -/
inductive Chain {α : Type u} (step : α → α → Prop) (I : α → Prop) : ℕ → α → α → Prop
  | nil {a : α} (ha : I a) : Chain step I 0 a a
  | cons {k : ℕ} {a b z : α} (ha : I a) (hab : step a b) (tail : Chain step I k b z) :
      Chain step I (k + 1) a z

theorem Chain.reachable {α : Type u} {step : α → α → Prop} {I : α → Prop}
    {k : ℕ} {a z : α} (h : Chain step I k a z) : Relation.ReflTransGen step a z := by
  induction h with
  | nil _ => exact .refl
  | cons _ hab _ ih => exact Relation.ReflTransGen.head hab ih

/-- A control on the complexity of each refinement gives the iterated complexity
bound for the entire sequence. -/
theorem Chain.complexity_le_iterate {α : Type u} {step : α → α → Prop} {I : α → Prop}
    (complexity : α → ℕ) (growth : ℕ → ℕ) (hg : Monotone growth)
    (hstep : ∀ a b, I a → step a b → complexity b ≤ growth (complexity a))
    {k : ℕ} {a z : α} (h : Chain step I k a z) :
    complexity z ≤ growth^[k] (complexity a) := by
  induction h with
  | nil _ => exact le_rfl
  | cons ha hab _ ih =>
    rw [Function.iterate_succ_apply]
    exact ih.trans (hg.iterate _ (hstep _ _ ha hab))

/-- A strict upper bound by `(budget + 1) * c` allows at most `budget` improving moves. -/
theorem exists_good_with_budget {α : Type u} (E : α → ℝ) (step : α → α → Prop)
    (I good : α → Prop) (c : ℝ)
    (hE : ∀ a, I a → 0 ≤ E a)
    (hdrop : ∀ a, I a → ¬ good a → ∃ b, step a b ∧ I b ∧ E b + c ≤ E a)
    (budget : ℕ) (start : α) (hstart : I start)
    (hbudget : E start < ((budget : ℝ) + 1) * c) :
    ∃ k z, k ≤ budget ∧ Chain step I k start z ∧ good z ∧ I z := by
  classical
  induction budget generalizing start with
  | zero =>
    have hg : good start := by
      by_contra hbad
      obtain ⟨b, _, hb, hdecr⟩ := hdrop start hstart hbad
      have hlt : E start < c := by simpa using hbudget
      linarith [hE b hb]
    exact ⟨0, start, Nat.le_refl _, .nil hstart, hg, hstart⟩
  | succ budget ih =>
    by_cases hg : good start
    · exact ⟨0, start, Nat.zero_le _, .nil hstart, hg, hstart⟩
    obtain ⟨b, hstep, hb, hdecr⟩ := hdrop start hstart hg
    have hbudget' : E b < ((budget : ℝ) + 1) * c := by
      rw [Nat.cast_succ] at hbudget
      linarith
    obtain ⟨k, z, hk, hchain, hgood, hinv⟩ := ih b hb hbudget'
    exact ⟨k + 1, z, Nat.succ_le_succ hk, .cons hstart hstep hchain, hgood, hinv⟩

/-- A nonnegative energy decreasing by at least `c` reaches a good state in at most
`⌊E start / c⌋₊` transitions. -/
theorem exists_good_of_energy {α : Type u} (E : α → ℝ) (step : α → α → Prop)
    (I good : α → Prop) (c : ℝ) (hc : 0 < c)
    (hE : ∀ a, I a → 0 ≤ E a)
    (hdrop : ∀ a, I a → ¬ good a → ∃ b, step a b ∧ I b ∧ E b + c ≤ E a)
    (start : α) (hstart : I start) :
    ∃ k z, k ≤ ⌊E start / c⌋₊ ∧ Chain step I k start z ∧ good z ∧ I z := by
  apply exists_good_with_budget E step I good c hE hdrop _ start hstart
  exact (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (E start / c))

end W390Iteration
