import Mathlib

namespace W13IntervalCapacity

-- Arithmetic bridge for right-to-left minimum-cost orientation of a path.
-- `a` edges join the current vertex to the next vertex, which has
-- capacity `c`, of which `u` units have already been occupied.
theorem greedy_lower_bound {a c u z : ℕ}
    (h : a ≤ c - u + z) : a - (c-u) ≤ z := by omega

theorem greedy_monotone {a c u v : ℕ} (h : u ≤ v) :
    a - (c-u) ≤ a - (c-v) := by omega

theorem greedy_feasible {a c u : ℕ} :
    a - (a - (c-u)) ≤ c-u := by omega

-- The two adjacent capacities at shifts 14 and 15 are both one.
theorem three_choices_collision {a b c : ℕ}
    (ha : a = 14 ∨ a = 15) (hb : b = 14 ∨ b = 15)
    (hc : c = 14 ∨ c = 15) : a = b ∨ a = c ∨ b = c := by omega

-- Abstract exact modular certificate. The ordinary proof supplies the
-- six concrete divisor-pairing certificates, not a root solution.
theorem adjacent_three_obstruction {n : ℕ} (Good : ℕ → Prop)
    (ha : n ≡ 14 [MOD 29] ∨ n ≡ 15 [MOD 29])
    (hb : n ≡ 14 [MOD 31] ∨ n ≡ 15 [MOD 31])
    (hc : n ≡ 14 [MOD 37] ∨ n ≡ 15 [MOD 37])
    (hAB : ∀ j : ℕ, (j=14 ∨ j=15) → n ≡ j [MOD 29] → n ≡ j [MOD 31] → ¬ Good n)
    (hAC : ∀ j : ℕ, (j=14 ∨ j=15) → n ≡ j [MOD 29] → n ≡ j [MOD 37] → ¬ Good n)
    (hBC : ∀ j : ℕ, (j=14 ∨ j=15) → n ≡ j [MOD 31] → n ≡ j [MOD 37] → ¬ Good n) :
    ¬ Good n := by
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact hAB 14 (Or.inl rfl) ha hb
    · rcases hc with hc | hc
      · exact hAC 14 (Or.inl rfl) ha hc
      · exact hBC 15 (Or.inr rfl) hb hc
  · rcases hb with hb | hb
    · rcases hc with hc | hc
      · exact hBC 14 (Or.inl rfl) hb hc
      · exact hAC 15 (Or.inr rfl) ha hc
    · exact hAB 15 (Or.inr rfl) ha hb

#print axioms greedy_lower_bound
#print axioms greedy_monotone
#print axioms greedy_feasible
#print axioms three_choices_collision
#print axioms adjacent_three_obstruction
end W13IntervalCapacity
