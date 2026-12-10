import Mathlib

open scoped BigOperators

namespace Erdos552

/-- Finite linear defect gap, including the private-neighbor count.
    The hypotheses are the exact identities of a symmetric regular binary
    matrix at projective-plane order, with its off-diagonal Gram error. -/
theorem sparse_completion_gap_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B E : ι → ι → ℤ) (d : ℤ)
    (hbin : ∀ x i, B x i = 0 ∨ B x i = 1)
    (hcol : ∀ i, (∑ x, B x i) = d)
    (hrow : ∀ i, (∑ k, E i k) = 0)
    (hcross : ∀ i k, i ≠ k → (∑ x, B x i * B x k) = 1 + E i k)
    (hcomm : ∀ x j, (∑ k, B x k * E k j) = ∑ k, E x k * B k j)
    (hne : ∃ i j, E i j ≠ 0) :
    d ≤ 2 * ∑ i, ∑ j, max (E i j) 0 := by
  classical
  let p : ι → ℤ := fun i => ∑ j, max (E i j) 0
  let S : Finset ι := Finset.univ.filter (fun i => ∃ j, E i j ≠ 0)
  have hs (i : ι) : i ∈ S ↔ ∃ j, E i j ≠ 0 := by simp [S]
  have hz (a b : ι) (ha : a ∉ S) : E a b = 0 := by
    by_contra h
    exact ha ((hs a).2 ⟨b, h⟩)
  have hp0 (a : ι) : 0 ≤ p a := by
    dsimp [p]
    exact Finset.sum_nonneg (fun k _ => le_max_right _ _)
  have hmax (a b : ι) : max (E a b) 0 ≤ p a := by
    dsimp [p]
    exact Finset.single_le_sum (fun k _ => le_max_right (E a k) 0)
      (Finset.mem_univ b)
  have hp1 (a : ι) (ha : a ∈ S) : 1 ≤ p a := by
    by_contra h
    have hpz : p a = 0 := by have := hp0 a; omega
    have hnonpos (k : ι) : E a k ≤ 0 := by
      have hh := hmax a k
      rw [hpz] at hh
      exact le_trans (le_max_left _ _) hh
    obtain ⟨b, hb⟩ := (hs a).1 ha
    have hrest : (∑ k ∈ Finset.univ.erase b, E a k) ≤ 0 :=
      Finset.sum_nonpos (fun k _ => hnonpos k)
    have hsplit : (∑ k ∈ Finset.univ.erase b, E a k) + E a b = 0 := by
      rw [Finset.sum_erase_add Finset.univ (fun k => E a k) (Finset.mem_univ b)]
      exact hrow a
    have := hnonpos b
    omega
  have hB0 (x i : ι) : 0 ≤ B x i := by
    rcases hbin x i with h | h <;> omega
  obtain ⟨i, j, hij⟩ := hne
  have hpriv (x : ι) (hx : x ∉ S) (hxi : B x i = 1) :
      ∃ k ∈ S.erase i, B x k = 1 := by
    by_contra h
    have hsum : (∑ k, B x k * E k j) = B x i * E i j := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        by_cases hk : k ∈ S
        · rcases hbin x k with hzero | hone
          · rw [hzero, zero_mul]
          · exact False.elim (h ⟨k, Finset.mem_erase.mpr ⟨hki, hk⟩, hone⟩)
        · rw [hz k j hk, mul_zero]
      · simp
    have hr : (∑ k, E x k * B k j) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [hz x k hx, zero_mul]
    have hh := hcomm x j
    rw [hsum, hr, hxi, one_mul] at hh
    exact hij hh
  have hpoint (x : ι) : B x i ≤ p x + ∑ k ∈ S.erase i, B x i * B x k := by
    have hnn : 0 ≤ ∑ k ∈ S.erase i, B x i * B x k :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hB0 x i) (hB0 x k))
    rcases hbin x i with hx0 | hx1
    · calc
        B x i = 0 := hx0
        _ ≤ p x + ∑ k ∈ S.erase i, B x i * B x k := add_nonneg (hp0 x) hnn
    · by_cases hx : x ∈ S
      · calc
          B x i = 1 := hx1
          _ ≤ p x := hp1 x hx
          _ ≤ p x + ∑ k ∈ S.erase i, B x i * B x k := le_add_of_nonneg_right hnn
      · obtain ⟨k, hk, hk1⟩ := hpriv x hx hx1
        have hsingle : B x i * B x k ≤ ∑ l ∈ S.erase i, B x i * B x l :=
          Finset.single_le_sum (fun l _ => mul_nonneg (hB0 x i) (hB0 x l)) hk
        rw [hx1, hk1, one_mul] at hsingle
        rw [hx1]
        linarith [hp0 x]
  have hsubset : S.erase i ⊆ Finset.univ.erase i := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
  have hsubp : (∑ k ∈ S.erase i, p k) ≤ ∑ k ∈ Finset.univ.erase i, p k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hp0 k)
  have hsubmax : (∑ k ∈ S.erase i, max (E i k) 0) ≤ p i := by
    dsimp [p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => le_max_right _ _)
  have hpsplit : (∑ k ∈ Finset.univ.erase i, p k) + p i = ∑ k, p k :=
    Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)
  have hoverlap : (∑ k ∈ S.erase i, ∑ x, B x i * B x k) ≤ ∑ k, p k := by
    calc
      _ = ∑ k ∈ S.erase i, (1 + E i k) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hcross i k (Ne.symm (Finset.mem_erase.mp hk).1)
      _ ≤ ∑ k ∈ S.erase i, (p k + max (E i k) 0) := by
        apply Finset.sum_le_sum
        intro k hk
        have hpk := hp1 k (Finset.mem_erase.mp hk).2
        have he := le_max_left (E i k) 0
        omega
      _ = (∑ k ∈ S.erase i, p k) + ∑ k ∈ S.erase i, max (E i k) 0 :=
        Finset.sum_add_distrib
      _ ≤ ∑ k, p k := by linarith
  calc
    d = ∑ x, B x i := (hcol i).symm
    _ ≤ ∑ x, (p x + ∑ k ∈ S.erase i, B x i * B x k) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = (∑ x, p x) + ∑ k ∈ S.erase i, ∑ x, B x i * B x k := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ 2 * ∑ x, p x := by linarith
    _ = 2 * ∑ x, ∑ y, max (E x y) 0 := rfl

end Erdos552

#print axioms Erdos552.sparse_completion_gap_full
