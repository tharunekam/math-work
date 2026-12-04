import Support

/-!
Finite numerical certificates from the coupled Ramsey moment inequality.
The example recovers `R(3) ≤ 6`; no assertion about the asymptotic Ramsey
growth limit is made here.
-/

namespace Erdos77Certificate

/-- Failure of the coupled numerical inequality rules out an avoider at `N`.
The auxiliary off-diagonal thresholds may be replaced by any proved bounds. -/
theorem diagonalRamsey_le_of_coupled_certificate (s k q N A B : ℕ)
    (hs : 2 ≤ s) (hsk : s ≤ k)
    (hA : SimpleGraph.classicalRamsey s k - 1 ≤ A)
    (hB : SimpleGraph.classicalRamsey (k - s) k - 1 ≤ B)
    (hcertificate :
      2 ^ (q - 1) * (2 * A * N ^ q + N.choose s * B ^ q) <
        N * (N - 1) ^ q) :
    SimpleGraph.diagonalRamsey k ≤ N := by
  classical
  by_contra h
  obtain ⟨G, hG, hGc⟩ := Erdos77Bounds.exists_ramseyFree_of_lt
    (k := k) (l := k) (Nat.lt_of_not_ge h)
  have hmoment : N * (N - 1) ^ q ≤
      2 ^ (q - 1) *
        (2 * (SimpleGraph.classicalRamsey s k - 1) * N ^ q +
          N.choose s * (SimpleGraph.classicalRamsey (k - s) k - 1) ^ q) := by
    simpa only [Fintype.card_fin] using
      Erdos77Finite.coupled_ramsey_binomial_bound G s k q hs hsk hG hGc
  have hbound :
      2 ^ (q - 1) *
        (2 * (SimpleGraph.classicalRamsey s k - 1) * N ^ q +
          N.choose s * (SimpleGraph.classicalRamsey (k - s) k - 1) ^ q) ≤
      2 ^ (q - 1) * (2 * A * N ^ q + N.choose s * B ^ q) := by
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB q)
  exact (not_lt_of_ge (hmoment.trans hbound)) hcertificate

/-- A graph with no edge has a complete complementary graph. -/
theorem classicalRamsey_two_le (k : ℕ) :
    SimpleGraph.classicalRamsey 2 k ≤ k := by
  classical
  apply Nat.sInf_le
  intro G
  by_cases hG : G.CliqueFree 2
  · right
    rw [SimpleGraph.cliqueFree_two.mp hG, compl_bot]
    exact SimpleGraph.IsContained.rfl
  · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained 2).mp hG)

/-- Any one-vertex graph contains a singleton clique. -/
theorem classicalRamsey_one_le (k : ℕ) :
    SimpleGraph.classicalRamsey 1 k ≤ 1 := by
  apply Nat.sInf_le
  intro G
  left
  apply (SimpleGraph.not_cliqueFree_iff_top_isContained 1).mp
  intro hG
  exact hG {0} (by simp)

/-- The coupled moment certificate with `s=2`, `q=1`, `A=2`, and `B=0`
excludes a two-color triangle avoider on six vertices. -/
theorem diagonalRamsey_three_le_six : SimpleGraph.diagonalRamsey 3 ≤ 6 := by
  apply diagonalRamsey_le_of_coupled_certificate 2 3 1 6 2 0
  · decide
  · decide
  · have h := classicalRamsey_two_le 3
    omega
  · have h := classicalRamsey_one_le 3
    change SimpleGraph.classicalRamsey 1 3 - 1 ≤ 0
    omega
  · decide

end Erdos77Certificate

#print axioms Erdos77Certificate.diagonalRamsey_le_of_coupled_certificate
#print axioms Erdos77Certificate.classicalRamsey_two_le
#print axioms Erdos77Certificate.classicalRamsey_one_le
#print axioms Erdos77Certificate.diagonalRamsey_three_le_six
