import GreedySidon

namespace DenseSidon

/-- Membership in the increasing union has a finite witness. -/
def greedySet : Set ℕ := {x | ∃ n, x ∈ prefix n}

theorem greedySet_sidon : IsSidon greedySet := by
  intro a ha b hb c hc d hd eq
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  obtain ⟨l,hl⟩ := hd
  let t := i + j + k + l
  exact prefix_sidon t a (prefix_mono (show i ≤ t by dsimp [t]; omega) hi)
    b (prefix_mono (show j ≤ t by dsimp [t]; omega) hj)
    c (prefix_mono (show k ≤ t by dsimp [t]; omega) hk)
    d (prefix_mono (show l ≤ t by dsimp [t]; omega) hl) eq

theorem prefix_card_le_count (N : ℕ) :
    (prefix N).card ≤ (Set.Icc 1 N ∩ greedySet).ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun x hx => ⟨prefix_interval N hx, N, hx⟩)
    ((Set.finite_Icc 1 N).inter_of_left _)

theorem greedySet_infinite : greedySet.Infinite := by
  intro fin
  let K := greedySet.ncard
  let N := K ^ 3 + 1
  have hcard : (prefix N).card ≤ K := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => ⟨N, hx⟩) fin
  have hc := (prefix_cubic_bound N).trans (Nat.pow_le_pow_left hcard 3)
  exact (Nat.not_succ_le_self (K ^ 3)) hc

/-- One infinite Sidon set simultaneously witnesses every requested exponent through k=6. -/
theorem exponents_three_through_six :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ k : ℕ, 2 < k → k ≤ 6 → ∀ N : ℕ, 1 ≤ N →
        N ^ (k-2) ≤ ((Set.Icc 1 N) ∩ A).ncard ^ (2*k) := by
  refine ⟨greedySet, greedySet_infinite, greedySet_sidon, ?_⟩
  intro k hk upper N pos
  let D := (Set.Icc 1 N ∩ greedySet).ncard
  have cubic : N ≤ D ^ 3 :=
    (prefix_cubic_bound N).trans (Nat.pow_le_pow_left (prefix_card_le_count N) 3)
  have nonzero : D ≠ 0 := by
    rintro h
    rw [h] at cubic
    omega
  calc
    N ^ (k-2) ≤ (D ^ 3) ^ (k-2) := Nat.pow_le_pow_left cubic _
    _ = D ^ (3 * (k-2)) := (pow_mul _ _ _).symm
    _ ≤ D ^ (2*k) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero nonzero) (by omega)

end DenseSidon

#print axioms DenseSidon.greedySet_infinite
#print axioms DenseSidon.exponents_three_through_six
