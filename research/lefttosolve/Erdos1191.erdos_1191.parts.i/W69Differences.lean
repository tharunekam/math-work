import FormalConjecturesUtil

/-
The positive-difference counting argument is classical (Erdős and Turán).
The pinned formal-conjectures library already proves uniqueness of a positive
difference and counts ordered pairs in a single finite set. Here the same
difference interval pays for all the disjoint windows simultaneously.
-/

namespace Erdos1191Research

open scoped BigOperators

/-- If a Sidon set is sampled in disjoint windows of diameter at most `L`,
the sum of the ordered unequal-pair counts in the windows is at most `2 * L`.
The gaps between different windows can be arbitrarily large. -/
theorem disjoint_window_difference_budget {ι : Type*} (I : Finset ι)
    (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (W : ι → Finset ℕ) (L : ℕ)
    (hsub : ∀ i ∈ I, W i ⊆ A) (hdisj : (I : Set ι).PairwiseDisjoint W)
    (hdiam : ∀ i ∈ I, ∀ a ∈ W i, ∀ b ∈ W i, a - b ≤ L) :
    (∑ i ∈ I, (W i).card * ((W i).card - 1)) ≤ 2 * L := by
  classical
  let P (i : ι) : Finset (ℕ × ℕ) := ((W i) ×ˢ (W i)).filter fun p => p.2 < p.1
  have hP : (I : Set ι).PairwiseDisjoint P := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact Finset.disjoint_left.mp (hdisj hi hj hij)
      (Finset.mem_product.mp (Finset.mem_filter.mp hpi).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hpj).1).1
  have endpoints (p : ℕ × ℕ) (hp : p ∈ I.biUnion P) :
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1 ∧ p.1 - p.2 ≤ L := by
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hab, hlt⟩ := Finset.mem_filter.mp hpi
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨hsub i hi ha, hsub i hi hb, hlt, hdiam i hi _ ha _ hb⟩
  have hcard : (I.biUnion P).card ≤ (Finset.Icc 1 L).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 - p.2)
    · intro p hp
      obtain ⟨_, _, hlt, hle⟩ := endpoints p hp
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    · intro p hp q hq heq
      obtain ⟨hpa, hpb, hp_lt, _⟩ := endpoints p hp
      obtain ⟨hqa, hqb, hq_lt, _⟩ := endpoints q hq
      obtain ⟨ha, hb⟩ :=
        Finset.IsSidon.eq_of_tsub hA hpa hpb hqa hqb hp_lt hq_lt heq
      exact Prod.ext ha hb
  have hsum : (∑ i ∈ I, (P i).card) ≤ L := by
    simpa [Finset.card_biUnion hP, Nat.card_Icc] using hcard
  calc
    (∑ i ∈ I, (W i).card * ((W i).card - 1)) = ∑ i ∈ I, 2 * (P i).card := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.two_mul_card_product_filter_gt (W i)).symm
    _ = 2 * ∑ i ∈ I, (P i).card := by rw [Finset.mul_sum]
    _ ≤ 2 * L := Nat.mul_le_mul_left 2 hsum

end Erdos1191Research
