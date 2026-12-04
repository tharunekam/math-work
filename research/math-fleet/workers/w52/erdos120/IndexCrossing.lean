module

public import Init

public section

namespace Erdos120

/-- Every unbounded tail of a sequence of indices crosses each higher level
in one step. No monotonicity or injectivity of the index sequence is needed. -/
theorem crosses_every_future_level (g : Nat → Nat) (K M : Nat)
    (hstart : g K ≤ M) (hreaches : ∃ n ≥ K, M < g n) :
    ∃ k ≥ K, g k ≤ M ∧ M < g (k + 1) := by
  apply Classical.byContradiction
  intro h
  have trapped (d : Nat) : g (K + d) ≤ M := by
    induction d with
    | zero => simpa using hstart
    | succ d ih =>
      apply Nat.le_of_not_gt
      intro hcross
      exact h ⟨K + d, by omega, ih, hcross⟩
  obtain ⟨n, hn, hgn⟩ := hreaches
  have htrapped := trapped (n - K)
  have hn' : K + (n - K) = n := by omega
  rw [hn'] at htrapped
  omega

#print axioms crosses_every_future_level

end Erdos120
