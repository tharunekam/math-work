import Mathlib.Combinatorics.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace Erdos203.Averaging

/-- A root class can cover at least the average number of residual exponent pairs.
    The finite type U can be the subtype of cells presently uncovered. -/
theorem exists_phase {U B : Type*} [Fintype U] [Fintype B] [Nonempty B]
    [DecidableEq B] (required : U → B) :
    ∃ b : B, (Fintype.card U : ℚ) / (Fintype.card B : ℚ) ≤
      ((Finset.univ.filter (fun u : U => required u = b)).card : ℚ) := by
  apply Fintype.exists_le_card_fiber_of_nsmul_le_card (f := required)
  have hB : (Fintype.card B : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [nsmul_eq_mul]
  exact le_of_eq (by field_simp)

/-- If raising to the seventh power is invertible on the phase group, the same
    estimate holds when one prescribes a seventh root of the multiplier. -/
theorem exists_seventh_power_phase {U G : Type*} [Fintype U] [Group G]
    [Fintype G] [DecidableEq G] (h : (Nat.card G).Coprime 7) (target : U → G) :
    ∃ x : G, (Fintype.card U : ℚ) / (Fintype.card G : ℚ) ≤
      ((Finset.univ.filter (fun u : U => target u = x ^ 7)).card : ℚ) := by
  obtain ⟨y, hy⟩ := exists_phase target
  let e : G ≃ G := powCoprime h
  refine ⟨e.symm y, ?_⟩
  have he : (e.symm y) ^ 7 = y := e.apply_symm_apply y
  simpa [he] using hy

end Erdos203.Averaging
