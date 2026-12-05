import IncidenceTrades

namespace EFLTrades

open Finset

variable {α : Type*} [DecidableEq α]

/-- Every point in a positive block must be met by a different opposite-sign
    block. Only the opposite blocks actually meeting the given block count. -/
theorem opposite_meeting_count (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0)
    {A : Finset α} (hA : A ∈ K) (hp : 0 < weight A) :
    A.card ≤ (K.filter fun B => weight B < 0 ∧ (A ∩ B).Nonempty).card := by
  classical
  let M := K.filter fun B => weight B < 0 ∧ (A ∩ B).Nonempty
  have hsub : A ⊆ M.biUnion (fun B => B ∩ A) := by
    intro x hx
    obtain ⟨B,hB,hn,hxB⟩ := negative_block_at K weight balance hA hp hx
    exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB, hn, ⟨x, mem_inter.mpr ⟨hx,hxB⟩⟩⟩,
      mem_inter.mpr ⟨hxB,hx⟩⟩
  have meet (B : Finset α) (hB : B ∈ M) : (B ∩ A).card ≤ 1 := by
    obtain ⟨hBK,hn,_⟩ := mem_filter.mp hB
    exact linear B hBK A hA (fun e => (not_lt_of_ge hp.le) (e ▸ hn))
  have bound := (card_le_card hsub).trans (card_biUnion_le_card_mul M
    (fun B => B ∩ A) 1 meet)
  simpa only [M, mul_one] using bound

/-- The column balances, summed over the points of A, give the corresponding
    weighted intersection identity. -/
theorem weighted_intersections_zero (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0) (A : Finset α) :
    ∑ B ∈ K, ((A ∩ B).card : ℝ) * weight B = 0 := by
  classical
  calc
    ∑ B ∈ K, ((A ∩ B).card : ℝ) * weight B =
        ∑ B ∈ K, ∑ x ∈ A, if x ∈ B then weight B else 0 := by
      apply sum_congr rfl
      intro B hB
      have hinter : A.filter (· ∈ B) = A ∩ B := by ext x; simp
      rw [← sum_filter]
      simp [hinter, nsmul_eq_mul]
    _ = ∑ x ∈ A, ∑ B ∈ K, if x ∈ B then weight B else 0 := sum_comm
    _ = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [← sum_filter]
      exact balance x

/-- Every positive block of size at least two has a disjoint positive block.
    The total mass and all point masses must vanish. -/
theorem same_sign_disjoint (K : Finset (Finset α)) (weight : Finset α → ℝ)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (total : ∑ B ∈ K, weight B = 0)
    (balance : ∀ x : α, ∑ B ∈ K.filter (x ∈ ·), weight B = 0)
    {A : Finset α} (hA : A ∈ K) (hp : 0 < weight A) (rank : 2 ≤ A.card) :
    ∃ B ∈ K, 0 < weight B ∧ Disjoint A B := by
  classical
  by_contra hfalse
  have hmiss (B : Finset α) (hB : B ∈ K) (hs : 0 < weight B) : ¬ Disjoint A B :=
    fun hd => hfalse ⟨B, hB, hs, hd⟩
  have leAll (B : Finset α) (hB : B ∈ K) :
      weight B ≤ ((A ∩ B).card : ℝ) * weight B := by
    by_cases hpos : 0 < weight B
    · have hi : (A ∩ B).Nonempty := not_disjoint_iff_nonempty_inter.mp (hmiss B hB hpos)
      have hc : 1 ≤ (A ∩ B).card := card_pos.mpr hi
      have hr : (1 : ℝ) ≤ ((A ∩ B).card : ℝ) := by exact_mod_cast hc
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hpos.le
    · have hne : A ≠ B := fun h => hpos (h ▸ hp)
      have hc := linear A hA B hB hne
      have hr : ((A ∩ B).card : ℝ) ≤ 1 := by exact_mod_cast hc
      simpa only [one_mul] using mul_le_mul_of_nonpos_right hr (le_of_not_gt hpos)
  have strict : weight A < ((A ∩ A).card : ℝ) * weight A := by
    have hc : 1 < A.card := by omega
    have hreal : (1 : ℝ) < (A.card : ℝ) := by exact_mod_cast hc
    simpa only [inter_self, one_mul] using mul_lt_mul_of_pos_right hreal hp
  have contra := sum_lt_sum (s := K) leAll ⟨A, hA, strict⟩
  rw [total, weighted_intersections_zero K weight balance A] at contra
  exact (lt_irrefl 0) contra

end EFLTrades
