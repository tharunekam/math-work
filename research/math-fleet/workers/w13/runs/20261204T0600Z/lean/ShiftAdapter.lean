module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat

/-!
# Exact shift adapter and finite divisor certificates for Erdős 647

These helpers retain the canonical supremum and divisor-count definitions.
They do not prove or refute the full existence question.
-/

@[expose] public section

namespace W13Erdos647

open ArithmeticFunction.sigma

/-- The exact inequality in the canonical Erdős 647 existence question. -/
def Good (n : ℕ) : Prop :=
  (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2

/-- Reflecting `m < n` to the positive shift `k = n - m` preserves the full condition.
The equivalence also holds at zero, where both sides are vacuous. -/
theorem good_iff_shift (n : ℕ) :
    Good n ↔ ∀ k : ℕ, 0 < k → k ≤ n → σ 0 (n - k) ≤ k + 2 := by
  rw [Good, ciSup_le_iff' (Set.finite_range _).bddAbove]
  constructor
  · intro h k hk hkn
    have hlt : n - k < n := by omega
    have hm := h ⟨n - k, hlt⟩
    change n - k + σ 0 (n - k) ≤ n + 2 at hm
    omega
  · intro h m
    have hk : 0 < n - (m : ℕ) := by omega
    have hkn : n - (m : ℕ) ≤ n := Nat.sub_le _ _
    have hm := h (n - (m : ℕ)) hk hkn
    have hsub : n - (n - (m : ℕ)) = (m : ℕ) := by omega
    rw [hsub] at hm
    omega

/-- A failed supremum inequality has one exact shifted witness. -/
theorem not_good_iff_exists_shift (n : ℕ) :
    ¬ Good n ↔ ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ k + 2 < σ 0 (n - k) := by
  rw [good_iff_shift]
  simp only [not_forall, exists_prop, not_le]


#print axioms good_iff_shift
#print axioms not_good_iff_exists_shift

end W13Erdos647
