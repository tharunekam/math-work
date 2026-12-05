import ForcedEastCone
import Rule30FiniteDeadline

/-! Comparing two singleton snapshots with equal finite center traces locates a forced eastern discrepancy. -/

namespace W51.TwoFronts

open W51.ForcedEast W51.WestInverse W51.Rule30Strip

private abbrev clock (T : ℕ) (k : ℕ) := Rule30.centerColumn (T + k)
private abbrev initial (T : ℕ) (j : ℕ) := Rule30.state T ((j + 1 : ℕ) : ℤ)
private abbrev neighbor (T : ℕ) (k : ℕ) := Rule30.state (T + k) 1

/-- At a restart, a common center clock through d ticks and an equal
initial eastern interval of length d give equal observations at site +1
for the first d ticks. -/
theorem eastern_window (T U d : ℕ)
    (hc : ∀ k ≤ d, Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k))
    (hi : ∀ j : ℕ, 0 < j → j ≤ d → Rule30.state T (j : ℤ) = Rule30.state U (j : ℤ))
    (k : ℕ) (hk : k < d) :
    Rule30.state (T+k) 1 = Rule30.state (U+k) 1 := by
  have rows (j : ℕ) (hj : j ≤ 1+k) :
      east (clock T) (initial T) 0 j = east (clock U) (initial U) 0 j := by
    cases j with
    | zero => exact hc 0 (by omega)
    | succ j => exact hi (j+1) (by omega) (by omega)
  have h := shrinking_cone (clock T) (clock U) (initial T) (initial U) 0 k 1
    (fun j _ hj => hc j (by omega)) rows 1 (by omega)
  simpa only [Nat.zero_add, clock, initial, canonical_restart, Nat.cast_one] using h

/-- An observed western discrepancy at initial depth d forces an
initial eastern discrepancy no farther than d whenever the two center
traces match through d. -/
theorem east_mismatch_of_west (T U d : ℕ)
    (hc : ∀ k ≤ d, Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k))
    (hw : Rule30.state T (-(d : ℤ)) ≠ Rule30.state U (-(d : ℤ))) :
    ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ Rule30.state T (j : ℤ) ≠ Rule30.state U (j : ℤ) := by
  classical
  by_contra missing
  have he (j : ℕ) (hj : 0 < j) (hd : j ≤ d) :
      Rule30.state T (j : ℤ) = Rule30.state U (j : ℤ) :=
    Classical.byContradiction fun bad => missing ⟨j,hj,hd,bad⟩
  have h := window_test U d (clock T) (neighbor T) hc
    (fun k hk => eastern_window T U d hc he k hk) d (Nat.le_refl _)
  exact hw ((decode_true T d 0).symm.trans h)

/-- The cell immediately east of the left edge is always black
after the first tick. -/
theorem left_inner_black (t : ℕ) : Rule30.state (t+1) (-(t : ℤ)) = true := by
  rw [Rule30.state_succ, Rule30.step, left_exterior t (-(t : ℤ)-1) (by omega), left_edge t]
  rfl

/-- For two rows at least two ticks apart, a center collision through
the penultimate western depth forces different initial eastern sites
strictly inside the later light cone. -/
theorem interior_east_mismatch (T V : ℕ) (ages : T < V)
    (hc : ∀ k ≤ V, Rule30.centerColumn (T+k) = Rule30.centerColumn ((V+1)+k)) :
    ∃ j : ℕ, 0 < j ∧ j ≤ V ∧ Rule30.state T (j : ℤ) ≠ Rule30.state (V+1) (j : ℤ) := by
  apply east_mismatch_of_west T (V+1) V hc
  rw [left_exterior T (-(V : ℤ)) (by omega), left_inner_black V]
  decide

/-- The converse spatial implication fails even on the singleton orbit:
ages zero and three have two identical center samples and matching
western neighbors, with distinct eastern neighbors. -/
theorem asymmetric_at_zero_three :
    Rule30.centerColumn 0 = Rule30.centerColumn 3 ∧
    Rule30.centerColumn 1 = Rule30.centerColumn 4 ∧
    Rule30.state 0 (-1) = Rule30.state 3 (-1) ∧
    Rule30.state 0 1 ≠ Rule30.state 3 1 := by decide

end W51.TwoFronts
