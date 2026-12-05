import W69Energy
import W69Differences

/-! # Finite difference constraint for a lower bound on all prefix counts -/

open Finset
open scoped BigOperators

namespace W69Finite

/-- A decreasing lower profile for cumulative bin populations forces many
distinct allowed positive differences within bins of the same color. -/
theorem localized_difference_constraint {κ : Type*} (n : ℕ) (J : Finset κ)
    (A D : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (W : ℕ × κ → Finset ℕ)
    (hsub : ∀ p ∈ range n ×ˢ J, W p ⊆ A)
    (hdisj : ((range n ×ˢ J : Finset (ℕ × κ)) : Set (ℕ × κ)).PairwiseDisjoint W)
    (hallowed : ∀ p ∈ range n ×ˢ J, ∀ a ∈ W p, ∀ b ∈ W p, b < a → a - b ∈ D)
    (v : ℕ → ℝ) (hfinal : 0 ≤ v n)
    (hdec : ∀ i < n, v (i + 1) ≤ v i)
    (hprefix : ∀ k ≤ n, 0 ≤
      ∑ i ∈ range k, (((∑ r ∈ J, (W (i, r)).card : ℕ) : ℝ) - v i)) :
    (∑ i ∈ range n, (v i) ^ 2) ≤
      ((J.card * (2 * D.card + ∑ i ∈ range n, ∑ r ∈ J, (W (i, r)).card) : ℕ) : ℝ) := by
  refine (W69Energy.prefix_square_energy
    (fun i => ((∑ r ∈ J, (W (i, r)).card : ℕ) : ℝ)) v n hfinal hdec hprefix).trans ?_
  exact_mod_cast Erdos1191Research.residue_bin_population_sq_sum
    (range n) J A hA W D hsub hdisj hallowed

/-- A previously placed block already represents every gap in `U`.
If each new cell has positive differences in `D`, its available gaps lie in
`D \\ U`. Summing over cells bounds the total number of new marks. -/
theorem finite_extension_bound {ι : Type*} (I : Finset ι) (A F D U : Finset ℕ)
    (hA : IsSidon (A : Set ℕ)) (W : ι → Finset ℕ) (hF : F ⊆ A)
    (hsub : ∀ i ∈ I, W i ⊆ A) (hdisj : (I : Set ι).PairwiseDisjoint W)
    (hold : ∀ i ∈ I, Disjoint (W i) F)
    (hallowed : ∀ i ∈ I, ∀ a ∈ W i, ∀ b ∈ W i, b < a → a - b ∈ D)
    (hused : ∀ d ∈ U, ∃ a ∈ F, ∃ b ∈ F, b < a ∧ a - b = d) :
    (∑ i ∈ I, (W i).card) ^ 2 ≤
      I.card * (2 * (D \ U).card + ∑ i ∈ I, (W i).card) :=
  Erdos1191Research.population_sq_le_of_pair_budget I (fun i => (W i).card) _
    (Erdos1191Research.disjoint_window_fresh_differences I A hA W D F U hF
      hsub hdisj hold hallowed hused)

end W69Finite
