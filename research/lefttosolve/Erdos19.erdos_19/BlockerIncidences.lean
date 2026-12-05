import PairPalette

open Finset

namespace Erdos19Packing

/-- Through any point of a designated line X, the other lines occupy disjoint
sets of at least r − 1 points outside X. -/
private theorem outside_pencil_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    {X : Finset (Fin n)} (hX : X ∈ K) (hr : 2 ≤ r)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {v : Fin n} (hv : v ∈ X) :
    ((K.erase X).filter (fun B => v ∈ B)).card ≤ (n - X.card) / (r - 1) := by
  classical
  let P := (K.erase X).filter (fun B => v ∈ B)
  have data (B : Finset (Fin n)) (hB : B ∈ P) : B ≠ X ∧ B ∈ K ∧ v ∈ B := by
    obtain ⟨he, hvB⟩ := mem_filter.mp hB
    exact ⟨(mem_erase.mp he).1, (mem_erase.mp he).2, hvB⟩
  have apart : (P : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
    intro A hA B hB ne
    exact W64.PairPalette.erased_disjoint (data A hA).2.2 (data B hB).2.2
      (linear A (data A hA).2.1 B (data B hB).2.1 ne)
  have outside : P.biUnion (fun B => B.erase v) ⊆ univ \ X := by
    intro y hy
    obtain ⟨B, hB, hyB⟩ := mem_biUnion.mp hy
    refine mem_sdiff.mpr ⟨mem_univ _, fun hyX => ?_⟩
    have hd := W64.PairPalette.erased_disjoint (data B hB).2.2 hv
      (linear B (data B hB).2.1 X hX (data B hB).1)
    exact disjoint_left.mp hd hyB (mem_erase.mpr ⟨(mem_erase.mp hyB).1, hyX⟩)
  apply (Nat.le_div_iff_mul_le (show 0 < r - 1 by omega)).mpr
  calc
    P.card * (r - 1) = ∑ _B ∈ P, (r - 1) := by simp
    _ ≤ ∑ B ∈ P, (B.erase v).card := by
      apply sum_le_sum
      intro B hB
      rw [card_erase_of_mem (data B hB).2.2]
      exact Nat.sub_le_sub_right (size B (data B hB).2.1) 1
    _ = (P.biUnion (fun B => B.erase v)).card := (card_biUnion apart).symm
    _ ≤ ((univ : Finset (Fin n)) \ X).card := card_le_card outside
    _ = n - X.card := by rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin]

/-- The total number of other lines that block X is bounded by the sum of
its pencil capacities. The other lines need only have rank at least r. -/
theorem blocker_mass_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    {X : Finset (Fin n)} (hX : X ∈ K) (hXr : X.card = r) (hr : 2 ≤ r)
    (size : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    ((K.erase X).filter (fun B => (X ∩ B).Nonempty)).card ≤ r * ((n - r) / (r - 1)) := by
  classical
  let P (v : Fin n) := (K.erase X).filter (fun B => v ∈ B)
  have cover : (K.erase X).filter (fun B => (X ∩ B).Nonempty) ⊆ X.biUnion P := by
    intro B hB
    obtain ⟨he, v, hv⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨he, (mem_inter.mp hv).2⟩⟩
  calc
    _ ≤ (X.biUnion P).card := card_le_card cover
    _ ≤ ∑ v ∈ X, (P v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ X, ((n - r) / (r - 1)) := by
      apply sum_le_sum
      intro v hv
      simpa only [hXr] using outside_pencil_bound K hX hr size linear hv
    _ = r * ((n - r) / (r - 1)) := by simp [hXr]

/-- If all k color classes block a hole, then at least 2k − T classes have
a unique blocker, where T bounds the number of distinct blocking lines. -/
theorem unique_blocker_count {α ι : Type*} [DecidableEq α] (I : Finset ι)
    (B : ι → Finset α) (blocking : Finset α) (hit : ∀ i ∈ I, (B i).Nonempty)
    (apart : (I : Set ι).PairwiseDisjoint B) (sub : ∀ i ∈ I, B i ⊆ blocking) :
    2 * I.card ≤ (I.filter (fun i => (B i).card = 1)).card + blocking.card := by
  classical
  have unionSub : I.biUnion B ⊆ blocking := by
    intro b hb
    obtain ⟨i, hi, hbi⟩ := mem_biUnion.mp hb
    exact sub i hi hbi
  have total : ∑ i ∈ I, (B i).card ≤ blocking.card := by
    rw [← card_biUnion apart]
    exact card_le_card unionSub
  calc
    2 * I.card = ∑ _i ∈ I, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ I, ((if (B i).card = 1 then 1 else 0) + (B i).card) := by
      apply sum_le_sum
      intro i hi
      have pos := card_pos.mpr (hit i hi)
      split_ifs <;> omega
    _ = (I.filter (fun i => (B i).card = 1)).card + ∑ i ∈ I, (B i).card := by
      simp [sum_add_distrib, sum_boole]
    _ ≤ _ := Nat.add_le_add_left total _

end Erdos19Packing
