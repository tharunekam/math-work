import MinimumExtension
import MinimumInduction

open Finset

namespace Erdos19Packing

/-- A finite linear family is n-colorable if each possible minimum rank
satisfies the deletion bound. The family can contain lines of different sizes. -/
theorem minimum_rank_range {n : ℕ} (K : Finset (Finset (Fin n)))
    (rank : ∀ A ∈ K, 2 ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (cutoff : ∀ x ∈ K, let t := x.card
                         let M := (n - 1) / (t - 1) + (t - 1) * (t - 1)
                         K.card + 2 * M + max M (t * t) ≤ 3 * n) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  by_cases empty : K = ∅
  · subst K
    exact ⟨fun A => False.elim (notMem_empty _ A.property),
      fun A => False.elim (notMem_empty _ A.property)⟩
  obtain ⟨A,hA⟩ := nonempty_iff_ne_empty.mpr empty
  have small : A.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ A
  have positive : 0 < n := by have h := rank A hA; omega
  apply color_of_min_deletion_extension (fun F => F ⊆ K) positive
    (fun sub good => sub.trans good) _ K Subset.rfl
  intro F x c sub hx minimum old
  have localBound := cutoff x (sub hx)
  have cardBound := card_le_card sub
  apply extend_minimum_coloring F x c hx rfl (rank x (sub hx)) minimum
    (fun A ha B hb => linear A (sub ha) B (sub hb)) old
  dsimp only at localBound ⊢
  omega

end Erdos19Packing
