import Mathlib

open scoped BigOperators

namespace MathFleet.W104.AffineIntersection

/-- Exact double-counted kernel excess, for any fixed-point-preserving map
over a finite field of characteristic two. The Frobenius specialization
identifies the right side as Q - 2^g. This is an auxiliary research theorem,
not a solution of the registered universal problem. -/
theorem kernel_excess_count (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (sigma : F → F) (hzero : sigma 0 = 0) (hone : sigma 1 = 1)
    (hchar : ∀ x : F, x + x = 0) :
    (∑ a : F, (Finset.univ.filter (fun u : F =>
      u ≠ 0 ∧ u ≠ 1 ∧ a * (u + sigma u) = u ^ 2 + sigma u)).card) =
    (Finset.univ.filter (fun u : F => sigma u ≠ u)).card := by
  classical
  let P (a u : F) : Prop :=
    u ≠ 0 ∧ u ≠ 1 ∧ a * (u + sigma u) = u ^ 2 + sigma u
  have hcolumn (u : F) :
      (∑ a : F, if P a u then (1 : ℕ) else 0) =
        if sigma u ≠ u then 1 else 0 := by
    by_cases hf : sigma u = u
    · have hn (a : F) : ¬ P a u := by
        change ¬ (u ≠ 0 ∧ u ≠ 1 ∧ a * (u + sigma u) = u ^ 2 + sigma u)
        rintro ⟨hu0, hu1, he⟩
        rw [hf, hchar, mul_zero] at he
        have hm : u * (u + 1) = 0 := by
          rw [mul_add, mul_one, ← pow_two, ← he]
        rcases mul_eq_zero.mp hm with hz | ho
        · exact hu0 hz
        · apply hu1
          calc
            u = u + (1 + 1) := by rw [hchar, add_zero]
            _ = (u + 1) + 1 := (add_assoc u 1 1).symm
            _ = 1 := by rw [ho, zero_add]
      simp [hn, hf]
    · have hu0 : u ≠ 0 := by
        intro h
        subst u
        exact hf hzero
      have hu1 : u ≠ 1 := by
        intro h
        subst u
        exact hf hone
      have hc : u + sigma u ≠ 0 := by
        intro hz
        apply hf
        calc
          sigma u = 0 + sigma u := (zero_add _).symm
          _ = (u + u) + sigma u := by rw [hchar]
          _ = u + (u + sigma u) := add_assoc _ _ _
          _ = u := by rw [hz, add_zero]
      let a0 : F := (u ^ 2 + sigma u) / (u + sigma u)
      have ha0 : a0 * (u + sigma u) = u ^ 2 + sigma u := by
        dsimp [a0]
        exact div_mul_cancel₀ _ hc
      have hp (a : F) : P a u ↔ a = a0 := by
        change (u ≠ 0 ∧ u ≠ 1 ∧ a * (u + sigma u) = u ^ 2 + sigma u) ↔ a = a0
        constructor
        · rintro ⟨_, _, he⟩
          exact mul_right_cancel₀ hc (he.trans ha0.symm)
        · intro h
          subst a
          exact ⟨hu0, hu1, ha0⟩
      simp [hp, hf]
  change (∑ a : F, (Finset.univ.filter (fun u => P a u)).card) =
    (Finset.univ.filter (fun u : F => sigma u ≠ u)).card
  calc
    (∑ a : F, (Finset.univ.filter (fun u => P a u)).card) =
        ∑ a : F, ∑ u : F, if P a u then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ u : F, ∑ a : F, if P a u then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ u : F, if sigma u ≠ u then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      exact hcolumn u
    _ = (Finset.univ.filter (fun u : F => sigma u ≠ u)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]

#print axioms MathFleet.W104.AffineIntersection.kernel_excess_count

end MathFleet.W104.AffineIntersection
