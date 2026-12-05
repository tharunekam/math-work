import Mathlib

open scoped BigOperators

namespace MO121687Supplement

/-- The original polynomial evaluated on the cumulative sums. -/
noncomputable def form {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ((1 / (n : ℝ)) * ∑ i, x i ^ n) ^ (2 * n - 2) -
    ∏ k, (1 / 2 : ℝ) *
      (x k ^ (2 * n - 2) + (∏ j ∈ Finset.univ.erase k, x j) ^ 2)

theorem form_binary {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n))
    (hs : S.card < n) (x : Fin n → ℝ)
    (hx : ∀ i, x i = if i ∈ S then 1 else 0) :
    form x = ((S.card : ℝ) / (n : ℝ)) ^ (2 * n - 2) -
      (if S.card + 1 = n then (1 / 2 : ℝ) ^ n else 0) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have he : 2 * n - 2 ≠ 0 := by omega
  have sumx : ∑ i, x i ^ n = (S.card : ℝ) := by
    calc
      ∑ i, x i ^ n = ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [hx i, hi, hn0]
      _ = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_ite_mem_eq S (fun _ => (1 : ℝ))
      _ = _ := by simp
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z ∉ S := by
    by_contra! hall
    have hU : S = Finset.univ := by ext i; simp [hall i]
    simpa [hU] using hs
  have hsub : S ⊆ Finset.univ.erase z := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    exact fun h => hz (h ▸ hi)
  have hz0 : x z = 0 := by simp [hx z, hz]
  unfold form
  rw [sumx, show 1 / (n : ℝ) * (S.card : ℝ) = (S.card : ℝ) / (n : ℝ) by ring]
  congr 1
  by_cases hone : S.card + 1 = n
  · rw [if_pos hone]
    have hS : S = Finset.univ.erase z := by
      apply Finset.eq_of_subset_of_card_le hsub
      have hcard : (Finset.univ.erase z).card = n - 1 := by simp
      omega
    calc
      _ = ∏ _ : Fin n, (1 / 2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = z
        · subst k
          have hp : (∏ j ∈ Finset.univ.erase z, x j) = 1 := by
            apply Finset.prod_eq_one
            intro j hj
            rw [hx j, if_pos (hS.symm ▸ hj)]
          rw [hp, hz0]
          simp [he]
        · have hkS : k ∈ S := hS.symm ▸ Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
          have hp : (∏ j ∈ Finset.univ.erase k, x j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩) hz0
          rw [hp, hx k, if_pos hkS]
          simp
      _ = _ := by simp
  · rw [if_neg hone]
    obtain ⟨w, hwz, hw⟩ : ∃ w : Fin n, w ≠ z ∧ w ∉ S := by
      by_contra! hall
      have hS : S = Finset.univ.erase z := by
        ext i
        exact ⟨fun hi => hsub hi, fun hi => hall i (Finset.mem_erase.mp hi).1⟩
      have hcard : S.card = n - 1 := by simp [hS]
      omega
    apply Finset.prod_eq_zero (i := z) (Finset.mem_univ z)
    have hp : (∏ j ∈ Finset.univ.erase z, x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwz, Finset.mem_univ _⟩)
        (by simp [hx w, hw])
    rw [hp, hz0]
    simp [he]

theorem form_neg {n : ℕ} (x : Fin n → ℝ) : form (-x) = form x := by
  classical
  have he : 2 * n - 2 = 2 * (n - 1) := by omega
  have negp (a : ℝ) (t : ℕ) : (-a) ^ t = (-1 : ℝ) ^ t * a ^ t := by
    rw [← mul_pow]
    simp
  have sign_sq (t : ℕ) : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm t 2, pow_mul]
    norm_num
  have sign_even : ((-1 : ℝ) ^ n) ^ (2 * n - 2) = 1 := by
    rw [he, pow_mul, sign_sq, one_pow]
  have evenp (a : ℝ) : (-a) ^ (2 * n - 2) = a ^ (2 * n - 2) := by
    rw [he, pow_mul, pow_mul]
    ring
  have hs : (∑ i, (-x i) ^ n) = (-1 : ℝ) ^ n * ∑ i, x i ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => negp (x i) n)
  have hp (k : Fin n) : (∏ j ∈ Finset.univ.erase k, -x j) ^ 2 =
      (∏ j ∈ Finset.univ.erase k, x j) ^ 2 := by
    have hh : (∏ j ∈ Finset.univ.erase k, -x j) =
        (-1 : ℝ) ^ (Finset.univ.erase k).card * ∏ j ∈ Finset.univ.erase k, x j := by
      calc
        _ = ∏ j ∈ Finset.univ.erase k, (-1 : ℝ) * x j := by simp
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hh, mul_pow, sign_sq, one_mul]
  unfold form
  simp only [Pi.neg_apply, hs, evenp, hp]
  rw [show 1 / (n : ℝ) * ((-1 : ℝ) ^ n * ∑ i, x i ^ n) =
      (-1 : ℝ) ^ n * (1 / (n : ℝ) * ∑ i, x i ^ n) by ring, mul_pow, sign_even, one_mul]

end MO121687Supplement
