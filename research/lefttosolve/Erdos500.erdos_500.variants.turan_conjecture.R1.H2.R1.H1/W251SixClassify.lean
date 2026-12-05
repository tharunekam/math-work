import W251Six

/-! # Coverage of the six-vertex representatives -/

namespace W251Six

private theorem interval_sound {depth start m : ℕ} (h : checkInterval depth start = true)
    (lo : start ≤ m) (hi : m < start + 2^depth) : accepted m = true := by
  induction depth generalizing start m with
  | zero =>
    simp only [pow_zero] at hi
    have e : m = start := by omega
    subst m
    exact h
  | succ depth ih =>
    have halves : checkInterval depth start = true ∧
        checkInterval depth (start+2^depth) = true := by
      simpa [checkInterval] using h
    rw [pow_succ] at hi
    by_cases half : m < start + 2^depth
    · exact ih halves.1 lo half
    · exact ih halves.2 (by omega) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Every twenty-bit mask passes the test. -/
theorem exhaustive : checkInterval 20 0 = true := by decide +kernel

/-- An admissible labeling that is minimal among the selected relabelings
is one of the 34 listed masks. -/
theorem mem_representatives {m : ℕ} (bound : m < 2^20) (adm : admissible m = true)
    (least : ∀ p ∈ bitPermutations, m ≤ relabel m p) : m ∈ representatives := by
  have test := interval_sound exhaustive (Nat.zero_le m) (by simpa using bound)
  have comparisons : bitPermutations.all (fun p => decide (m ≤ relabel m p)) = true :=
    List.all_eq_true.mpr (fun p hp => decide_eq_true (least p hp))
  simpa [accepted, adm, comparisons] using test

end W251Six
