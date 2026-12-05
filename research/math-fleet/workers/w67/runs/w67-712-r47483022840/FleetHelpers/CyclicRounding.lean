import FleetHelpers.CyclicBlocks

namespace FleetHelpers.CyclicRounding

private theorem choose_two (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem choose_three (n : ℕ) : 6 * n.choose 3 + 3*n^2 = n^3 + 2*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    nlinarith [choose_two n]

/-- Every congruence class of orders gains a quadratic finite-size term over
the five-ninths leading term in the cyclic construction. -/
theorem quadratic_gain (n : ℕ) :
    15 * n.choose 3 + 3*n^2 ≤ 27 * Hypergraph.cliqueExtremalNumber n 3 4 + 8*n := by
  obtain ⟨m, hm, hlt⟩ : ∃ m, n = 3*m + n%3 ∧ n%3 < 3 :=
    ⟨n/3, (Nat.div_add_mod n 3).symm, Nat.mod_lt _ (by decide)⟩
  have ht := choose_two m
  have ht₁ := choose_two (m+1)
  have htm := congrArg (fun t : ℕ => t*m) ht
  have ht₁m := congrArg (fun t : ℕ => t*m) ht₁
  have hz : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases hz with h | h | h
  · have size : m+m+m = n := by omega
    have a := CyclicBlocks.finite_bound m m m
    rw [size] at a
    have hn : n = 3*m := by omega
    rw [hn] at a ⊢
    nlinarith [choose_three (3*m)]
  · have size : m+1+m+m = n := by omega
    have a := CyclicBlocks.finite_bound (m+1) m m
    rw [size] at a
    have hn : n = 3*m+1 := by omega
    rw [hn] at a ⊢
    nlinarith [choose_three (3*m+1)]
  · have size : m+1+(m+1)+m = n := by omega
    have a := CyclicBlocks.finite_bound (m+1) (m+1) m
    rw [size] at a
    have hn : n = 3*m+2 := by omega
    rw [hn] at a ⊢
    nlinarith [choose_three (3*m+2)]

end FleetHelpers.CyclicRounding
