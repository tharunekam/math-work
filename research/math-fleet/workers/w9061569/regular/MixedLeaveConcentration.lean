import Mathlib

open scoped BigOperators

namespace Erdos552

theorem mixed_leave_block_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℤ) (L : ι → ι → ℤ) (R : κ → κ → ℤ)
    (r s : ℤ) (hne : r ≠ s)
    (hL : ∀ k, ∑ i, L i k = r)
    (hR : ∀ k, ∑ j, R k j = s)
    (hcomm : ∀ i j, (∑ k, L i k * A k j) = ∑ k, A i k * R k j)
    (hA : ∀ i j, 0 ≤ A i j) : ∀ i j, A i j = 0 := by
  classical
  let mass : ℤ := ∑ i, ∑ j, A i j
  have hl : (∑ i, ∑ j, ∑ k, L i k * A k j) = r * mass := by
    calc
      (∑ i, ∑ j, ∑ k, L i k * A k j) =
          ∑ i, ∑ k, ∑ j, L i k * A k j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, L i k * A k j := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, L i k * A k j := by
        apply Finset.sum_congr rfl
        intro k hk
        exact Finset.sum_comm
      _ = ∑ k, ∑ j, r * A k j := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_mul, hL]
      _ = r * mass := by simp only [mass, Finset.mul_sum]
  have hr : (∑ i, ∑ j, ∑ k, A i k * R k j) = mass * s := by
    calc
      (∑ i, ∑ j, ∑ k, A i k * R k j) =
          ∑ i, ∑ k, ∑ j, A i k * R k j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ i, ∑ k, A i k * s := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro k hk
        rw [← Finset.mul_sum, hR]
      _ = mass * s := by simp only [mass, Finset.sum_mul]
  have hc : (∑ i, ∑ j, ∑ k, L i k * A k j) =
      ∑ i, ∑ j, ∑ k, A i k * R k j := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact hcomm i j
  have heq : r * mass = mass * s := hl.symm.trans (hc.trans hr)
  have hz : (r - s) * mass = 0 := by nlinarith
  have hm : mass = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  intro i j
  have hrow : (∑ k, A i k) ≤ mass := by
    dsimp [mass]
    exact Finset.single_le_sum
      (fun t _ => Finset.sum_nonneg fun k _ => hA t k) (Finset.mem_univ i)
  have hent : A i j ≤ ∑ k, A i k :=
    Finset.single_le_sum (fun k _ => hA i k) (Finset.mem_univ j)
  exact le_antisymm (by linarith) (hA i j)

theorem mixed_leave_group_squares
    {ι : Type*} (S : Finset ι) (n : ι → ℤ) (m : ℤ)
    (hn : ∀ i ∈ S, 0 ≤ n i) (hm : ∀ i ∈ S, n i ≤ m) :
    (∑ i ∈ S, n i * n i) ≤ m * (∑ i ∈ S, n i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_right (hm i hi) (hn i hi))

theorem mixed_leave_degree_upper
    (d B D N : ℤ) (hB : 0 ≤ B) (hd : B + 2 ≤ d)
    (hn : N ≤ d * d + B * d) (hcap : D * (d - 1) ≤ N - 1) :
    D ≤ d + B + 2 := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < d - 1 by omega)
  nlinarith

theorem mixed_leave_threshold
    (d B C D M : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : 16 * (B + C + 2) ≤ d) (hD0 : 0 ≤ D)
    (hD : D ≤ d + B + 2) (hM : d * d - (B + C) * d ≤ M) :
    D * (D - 1) ≤ 2 * M := by
  have h1 : 16 * D ≤ 17 * d := by omega
  have h2 := mul_le_mul h1 h1 (show 0 ≤ 16 * D by omega)
    (show 0 ≤ 17 * d by omega)
  have h3 := mul_nonneg (show 0 ≤ d - 16 * (B + C) by omega)
    (show 0 ≤ d by omega)
  have hs : 0 ≤ d * d := mul_self_nonneg d
  nlinarith

theorem mixed_leave_first_concentration
    (M b D e : ℤ) (hm : 0 < M) (he : 0 ≤ e)
    (hD : D * (D - 1) ≤ 2 * M) (hcap : M * b ≤ e * D * (D - 1)) :
    b ≤ 2 * e := by
  have h1 := mul_le_mul_of_nonneg_left hD he
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) hm
  nlinarith

theorem mixed_leave_exterior_degree
    (d B C D a m : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : 16 * (B + C + 2) ≤ d) (hD : D ≤ d + B + 2)
    (ha : 0 ≤ a) (hm : d * d - (B + 3 * C) * d ≤ m)
    (hcap : m ≤ (D - 1) * a) :
    d - 2 * B - 3 * C - 1 ≤ a := by
  by_contra! hn
  have h1 := mul_nonneg (show 0 ≤ d + B + 2 - D by omega) ha
  have h2 := mul_nonneg (show 0 ≤ d - 2 * B - 3 * C - 1 - a by omega)
    (show 0 ≤ d + B + 1 by omega)
  have h3 := mul_pos (show 0 < B + 1 by omega)
    (show 0 < 2 * B + 3 * C + 1 by omega)
  nlinarith

theorem mixed_leave_pair_floor
    (d B C a : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : 16 * (B + C + 2) ≤ d) (ha : d - 2 * B - 3 * C - 1 ≤ a) :
    d * d ≤ 2 * a * (a - 1) := by
  have h1 : 3 * d ≤ 4 * a := by omega
  have h2 : 11 * d ≤ 16 * (a - 1) := by omega
  have hp := mul_le_mul h1 h2 (show 0 ≤ 11 * d by omega)
    (show 0 ≤ 4 * a by omega)
  have hs : 0 ≤ d * d := mul_self_nonneg d
  nlinarith

end Erdos552

#print axioms Erdos552.mixed_leave_block_zero
#print axioms Erdos552.mixed_leave_group_squares
#print axioms Erdos552.mixed_leave_degree_upper
#print axioms Erdos552.mixed_leave_threshold
#print axioms Erdos552.mixed_leave_first_concentration
#print axioms Erdos552.mixed_leave_exterior_degree
#print axioms Erdos552.mixed_leave_pair_floor
