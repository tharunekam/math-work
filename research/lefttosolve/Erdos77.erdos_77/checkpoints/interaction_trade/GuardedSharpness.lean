import GuardedDominance
import Mathlib.Tactic.FinCases

namespace Erdos77GuardedSharpness

open Erdos77AbstractIsolation Erdos77InteractionRank Erdos77InteractionRankBridge
open Erdos77GuardedDominance
open scoped BigOperators

noncomputable def rowOffset (i : Fin 3) : ℝ := if i = 0 then 1 else 9
noncomputable def colOffset (j : Fin 3) : ℝ := if j = 0 then 5 else 1
noncomputable def rowFactor (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 2 else -2
noncomputable def colFactor (j : Fin 3) : ℝ := if j = 0 then 0 else if j = 1 then 4 else -4

/-- Twice the matrix with rows (3,1,1), (7,9,1), (7,1,9). -/
noncomputable def W : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => rowOffset i + colOffset j + rowFactor i * colFactor j

theorem interaction_form : HasInteractionForm W rowOffset colOffset
    (fun _ : Fin 1 => rowFactor) (fun _ : Fin 1 => colFactor) := by
  intro i j
  simp [W]

theorem costs_pos (i j : Fin 3) : 0 < W i j := by
  fin_cases i <;> fin_cases j <;> norm_num [W, rowOffset, colOffset, rowFactor, colFactor]

theorem strictly_dominant (i : Fin 3) : (∑ j ∈ Finset.univ.erase i, W i j) < W i i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  fin_cases i <;> norm_num [W, rowOffset, colOffset, rowFactor, colFactor, *]

/-- The four private guard columns have prices 20, 20, 10, 10 on their owner.
Their interaction coefficients vanish, so the same row factors work throughout. -/
noncomputable def privateOffset (owner : Fin 3) (k : Fin 4) : ℝ :=
  (if k.val < 2 then 20 else 10) - rowOffset owner

theorem all_offsets_positive :
    (∀ i, 0 < rowOffset i) ∧ (∀ j, 0 < colOffset j) ∧ (∀ i k, 0 < privateOffset i k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [rowOffset]
  · intro j
    fin_cases j <;> norm_num [colOffset]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [privateOffset, rowOffset]

theorem private_pair_price (i : Fin 3) (k : Fin 4) :
    rowOffset i + privateOffset i k + rowFactor i * 0 =
      (if k.val < 2 then 20 else 10) := by
  rw [privateOffset, mul_zero, add_zero, add_comm, sub_add_cancel]

noncomputable def privateGuard (i : Fin 3) (y z t s : Bool) : ℝ :=
  10 * additiveGuard i y z t s

theorem privateGuard_optimal : OptimalGuards privateGuard := by
  intro i y z t s hyt hzs
  rcases additiveGuard_optimal i y z t s hyt hzs with h | h
  · exact Or.inl h
  · exact Or.inr (mul_lt_mul_of_pos_left h (by norm_num : (0 : ℝ) < 10))

/-- A positive profile with exactly one interaction suffices for the guarded
three-row abstract gadget. -/
theorem unique_good_minimum (x : (i : Fin 3) → Row (Off i)) (hx : ∀ i, hits (x i))
    (hne : x ≠ fun i => keep (Off i)) :
    (∀ i : Fin 3, hits (keep (Off i)) ∧ safe (keep (Off i))) ∧
    (∑ i, realRowCost W privateGuard i (keep (Off i))) < ∑ i, realRowCost W privateGuard i (x i) :=
  ⟨fun i => keep_hits_and_safe (Off i),
    unique_global_minimum W privateGuard privateGuard_optimal (fun i j => (costs_pos i j).le)
      strictly_dominant x hx hne⟩

/-- Any nonnegative strictly isolating profile on these three rows needs at
least one interaction, even with arbitrary real offsets and guard functions. -/
theorem at_least_one_interaction {r : ℕ} (M : Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin 3 → ℝ) (f g : Fin r → Fin 3 → ℝ) (hf : HasInteractionForm M a b f g)
    (hn : ∀ i j, 0 ≤ M i j) (guard : Fin 3 → Bool → Bool → Bool → Bool → ℝ)
    (hi : ∀ x : (i : Fin 3) → Row (Off i), (∀ i, hits (x i)) → (∃ i, ¬ safe (x i)) →
      (∑ i, realRowCost M guard i (keep (Off i))) < ∑ i, realRowCost M guard i (x i)) :
    1 ≤ r := by
  have h := size_le_of_global_isolation M a b f g hf hn guard hi
  omega

end Erdos77GuardedSharpness

#print axioms Erdos77GuardedSharpness.interaction_form
#print axioms Erdos77GuardedSharpness.costs_pos
#print axioms Erdos77GuardedSharpness.strictly_dominant
#print axioms Erdos77GuardedSharpness.all_offsets_positive
#print axioms Erdos77GuardedSharpness.private_pair_price
#print axioms Erdos77GuardedSharpness.privateGuard_optimal
#print axioms Erdos77GuardedSharpness.unique_good_minimum
#print axioms Erdos77GuardedSharpness.at_least_one_interaction
