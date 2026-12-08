import FormalConjecturesForMathlib.Combinatorics.Basic
import SidonLocalCounts

namespace DenseSidon

/-- Interprets the checked finite-window theorem with the catalogue's exact
Sidon predicate and interval intersection cardinality. -/
theorem finite_windows_suffice (C T : ℕ → ℕ)
    (finite : ∀ m : ℕ, ∃ S : Set ℕ, IsSidon S ∧
      ∀ k N : ℕ, 2 < k → k ≤ m → T k ≤ N → N ≤ m →
        N^(k-2) ≤ C k^(2*k) * ((Set.Icc 1 N) ∩ S).ncard^(2*k)) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ k : ℕ, 2 < k → ∃ c n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
        N^(k-2) ≤ c^(2*k) * ((Set.Icc 1 N) ∩ A).ncard^(2*k) := by
  let count := fun (S : Set ℕ) (N : ℕ) => ((Set.Icc 1 N) ∩ S).ncard
  have loc (A B : Set ℕ) (N : ℕ) (eq : ∀ t, t ≤ N → (A t ↔ B t)) :
      count A N = count B N := by
    apply congrArg Set.ncard
    apply Set.ext
    intro t
    constructor
    · rintro ⟨hi, ha⟩
      exact ⟨hi, (eq t hi.2).1 ha⟩
    · rintro ⟨hi, hb⟩
      exact ⟨hi, (eq t hi.2).2 hb⟩
  obtain ⟨A, hs, unbounded, hb⟩ := LocalCounts.choose_sidon C T count loc finite
  refine ⟨A, ?_, hs, fun k hk => ⟨C k, T k, fun N hN => hb k N hk hN⟩⟩
  intro hfin
  obtain ⟨N, hn⟩ := unbounded (Set.ncard A)
  exact Nat.not_lt_of_ge (Set.ncard_le_ncard Set.inter_subset_right hfin) hn

#print axioms finite_windows_suffice
end DenseSidon
