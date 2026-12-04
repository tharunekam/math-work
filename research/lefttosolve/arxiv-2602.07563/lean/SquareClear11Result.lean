import SquareClear11Adjoint
noncomputable section
namespace WastlundSquareClear11
open WastlundIntegerSchur
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def off (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop := ∀ i : ℕ, 1 ≤ i → i ≤ 11 → ∀ j : ℕ, j < i →
  (((11-j : ℕ):ℂ)*((11-11+i : ℕ):ℂ)-((i-j : ℕ):ℂ)*z)*L i j =
    ((11-11+i : ℕ):ℂ)*L (i-1) j + if j=0 then 0 else
      ((i-j+1 : ℕ):ℂ)*((11-j : ℕ):ℂ)*z*L i (j-1)+((11-j : ℕ):ℂ)*((11-11+i : ℕ):ℂ)*L (i-1) (j-1)
def diagonal (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop := ∀ i : ℕ, 1 ≤ i → i ≤ 11 →
  ((11-11+i : ℕ):ℂ)*L i i=z*L i (i-1)+((11-11+i : ℕ):ℂ)*L (i-1) (i-1)

theorem eliminate (u : ℂ) (L : ℕ → ℕ → ℂ) (h0 : L 0 0 = 1) (hO : off (11*u) L) (hD : diagonal (11*u) L) : D u * L 11 11 = w_0_0 u := by
  have h_1_0 := hO 1 (by decide) (by decide) 0 (by decide)
  have h_1_1 := hD 1 (by decide) (by decide)
  have h_2_0 := hO 2 (by decide) (by decide) 0 (by decide)
  have h_2_1 := hO 2 (by decide) (by decide) 1 (by decide)
  have h_2_2 := hD 2 (by decide) (by decide)
  have h_3_0 := hO 3 (by decide) (by decide) 0 (by decide)
  have h_3_1 := hO 3 (by decide) (by decide) 1 (by decide)
  have h_3_2 := hO 3 (by decide) (by decide) 2 (by decide)
  have h_3_3 := hD 3 (by decide) (by decide)
  have h_4_0 := hO 4 (by decide) (by decide) 0 (by decide)
  have h_4_1 := hO 4 (by decide) (by decide) 1 (by decide)
  have h_4_2 := hO 4 (by decide) (by decide) 2 (by decide)
  have h_4_3 := hO 4 (by decide) (by decide) 3 (by decide)
  have h_4_4 := hD 4 (by decide) (by decide)
  have h_5_0 := hO 5 (by decide) (by decide) 0 (by decide)
  have h_5_1 := hO 5 (by decide) (by decide) 1 (by decide)
  have h_5_2 := hO 5 (by decide) (by decide) 2 (by decide)
  have h_5_3 := hO 5 (by decide) (by decide) 3 (by decide)
  have h_5_4 := hO 5 (by decide) (by decide) 4 (by decide)
  have h_5_5 := hD 5 (by decide) (by decide)
  have h_6_0 := hO 6 (by decide) (by decide) 0 (by decide)
  have h_6_1 := hO 6 (by decide) (by decide) 1 (by decide)
  have h_6_2 := hO 6 (by decide) (by decide) 2 (by decide)
  have h_6_3 := hO 6 (by decide) (by decide) 3 (by decide)
  have h_6_4 := hO 6 (by decide) (by decide) 4 (by decide)
  have h_6_5 := hO 6 (by decide) (by decide) 5 (by decide)
  have h_6_6 := hD 6 (by decide) (by decide)
  have h_7_0 := hO 7 (by decide) (by decide) 0 (by decide)
  have h_7_1 := hO 7 (by decide) (by decide) 1 (by decide)
  have h_7_2 := hO 7 (by decide) (by decide) 2 (by decide)
  have h_7_3 := hO 7 (by decide) (by decide) 3 (by decide)
  have h_7_4 := hO 7 (by decide) (by decide) 4 (by decide)
  have h_7_5 := hO 7 (by decide) (by decide) 5 (by decide)
  have h_7_6 := hO 7 (by decide) (by decide) 6 (by decide)
  have h_7_7 := hD 7 (by decide) (by decide)
  have h_8_0 := hO 8 (by decide) (by decide) 0 (by decide)
  have h_8_1 := hO 8 (by decide) (by decide) 1 (by decide)
  have h_8_2 := hO 8 (by decide) (by decide) 2 (by decide)
  have h_8_3 := hO 8 (by decide) (by decide) 3 (by decide)
  have h_8_4 := hO 8 (by decide) (by decide) 4 (by decide)
  have h_8_5 := hO 8 (by decide) (by decide) 5 (by decide)
  have h_8_6 := hO 8 (by decide) (by decide) 6 (by decide)
  have h_8_7 := hO 8 (by decide) (by decide) 7 (by decide)
  have h_8_8 := hD 8 (by decide) (by decide)
  have h_9_0 := hO 9 (by decide) (by decide) 0 (by decide)
  have h_9_1 := hO 9 (by decide) (by decide) 1 (by decide)
  have h_9_2 := hO 9 (by decide) (by decide) 2 (by decide)
  have h_9_3 := hO 9 (by decide) (by decide) 3 (by decide)
  have h_9_4 := hO 9 (by decide) (by decide) 4 (by decide)
  have h_9_5 := hO 9 (by decide) (by decide) 5 (by decide)
  have h_9_6 := hO 9 (by decide) (by decide) 6 (by decide)
  have h_9_7 := hO 9 (by decide) (by decide) 7 (by decide)
  have h_9_8 := hO 9 (by decide) (by decide) 8 (by decide)
  have h_9_9 := hD 9 (by decide) (by decide)
  have h_10_0 := hO 10 (by decide) (by decide) 0 (by decide)
  have h_10_1 := hO 10 (by decide) (by decide) 1 (by decide)
  have h_10_2 := hO 10 (by decide) (by decide) 2 (by decide)
  have h_10_3 := hO 10 (by decide) (by decide) 3 (by decide)
  have h_10_4 := hO 10 (by decide) (by decide) 4 (by decide)
  have h_10_5 := hO 10 (by decide) (by decide) 5 (by decide)
  have h_10_6 := hO 10 (by decide) (by decide) 6 (by decide)
  have h_10_7 := hO 10 (by decide) (by decide) 7 (by decide)
  have h_10_8 := hO 10 (by decide) (by decide) 8 (by decide)
  have h_10_9 := hO 10 (by decide) (by decide) 9 (by decide)
  have h_10_10 := hD 10 (by decide) (by decide)
  have h_11_0 := hO 11 (by decide) (by decide) 0 (by decide)
  have h_11_1 := hO 11 (by decide) (by decide) 1 (by decide)
  have h_11_2 := hO 11 (by decide) (by decide) 2 (by decide)
  have h_11_3 := hO 11 (by decide) (by decide) 3 (by decide)
  have h_11_4 := hO 11 (by decide) (by decide) 4 (by decide)
  have h_11_5 := hO 11 (by decide) (by decide) 5 (by decide)
  have h_11_6 := hO 11 (by decide) (by decide) 6 (by decide)
  have h_11_7 := hO 11 (by decide) (by decide) 7 (by decide)
  have h_11_8 := hO 11 (by decide) (by decide) 8 (by decide)
  have h_11_9 := hO 11 (by decide) (by decide) 9 (by decide)
  have h_11_10 := hO 11 (by decide) (by decide) 10 (by decide)
  have h_11_11 := hD 11 (by decide) (by decide)
  norm_num at h_1_0 h_1_1 h_2_0 h_2_1 h_2_2 h_3_0 h_3_1 h_3_2 h_3_3 h_4_0 h_4_1 h_4_2 h_4_3 h_4_4 h_5_0 h_5_1 h_5_2 h_5_3 h_5_4 h_5_5 h_6_0 h_6_1 h_6_2 h_6_3 h_6_4 h_6_5 h_6_6 h_7_0 h_7_1 h_7_2 h_7_3 h_7_4 h_7_5 h_7_6 h_7_7 h_8_0 h_8_1 h_8_2 h_8_3 h_8_4 h_8_5 h_8_6 h_8_7 h_8_8 h_9_0 h_9_1 h_9_2 h_9_3 h_9_4 h_9_5 h_9_6 h_9_7 h_9_8 h_9_9 h_10_0 h_10_1 h_10_2 h_10_3 h_10_4 h_10_5 h_10_6 h_10_7 h_10_8 h_10_9 h_10_10 h_11_0 h_11_1 h_11_2 h_11_3 h_11_4 h_11_5 h_11_6 h_11_7 h_11_8 h_11_9 h_11_10 h_11_11
  linear_combination
    w_0_0 u * h0 +
    w_1_0 u * h_1_0 +
    w_1_1 u * h_1_1 +
    w_2_0 u * h_2_0 +
    w_2_1 u * h_2_1 +
    w_2_2 u * h_2_2 +
    w_3_0 u * h_3_0 +
    w_3_1 u * h_3_1 +
    w_3_2 u * h_3_2 +
    w_3_3 u * h_3_3 +
    w_4_0 u * h_4_0 +
    w_4_1 u * h_4_1 +
    w_4_2 u * h_4_2 +
    w_4_3 u * h_4_3 +
    w_4_4 u * h_4_4 +
    w_5_0 u * h_5_0 +
    w_5_1 u * h_5_1 +
    w_5_2 u * h_5_2 +
    w_5_3 u * h_5_3 +
    w_5_4 u * h_5_4 +
    w_5_5 u * h_5_5 +
    w_6_0 u * h_6_0 +
    w_6_1 u * h_6_1 +
    w_6_2 u * h_6_2 +
    w_6_3 u * h_6_3 +
    w_6_4 u * h_6_4 +
    w_6_5 u * h_6_5 +
    w_6_6 u * h_6_6 +
    w_7_0 u * h_7_0 +
    w_7_1 u * h_7_1 +
    w_7_2 u * h_7_2 +
    w_7_3 u * h_7_3 +
    w_7_4 u * h_7_4 +
    w_7_5 u * h_7_5 +
    w_7_6 u * h_7_6 +
    w_7_7 u * h_7_7 +
    w_8_0 u * h_8_0 +
    w_8_1 u * h_8_1 +
    w_8_2 u * h_8_2 +
    w_8_3 u * h_8_3 +
    w_8_4 u * h_8_4 +
    w_8_5 u * h_8_5 +
    w_8_6 u * h_8_6 +
    w_8_7 u * h_8_7 +
    w_8_8 u * h_8_8 +
    w_9_0 u * h_9_0 +
    w_9_1 u * h_9_1 +
    w_9_2 u * h_9_2 +
    w_9_3 u * h_9_3 +
    w_9_4 u * h_9_4 +
    w_9_5 u * h_9_5 +
    w_9_6 u * h_9_6 +
    w_9_7 u * h_9_7 +
    w_9_8 u * h_9_8 +
    w_9_9 u * h_9_9 +
    w_10_0 u * h_10_0 +
    w_10_1 u * h_10_1 +
    w_10_2 u * h_10_2 +
    w_10_3 u * h_10_3 +
    w_10_4 u * h_10_4 +
    w_10_5 u * h_10_5 +
    w_10_6 u * h_10_6 +
    w_10_7 u * h_10_7 +
    w_10_8 u * h_10_8 +
    w_10_9 u * h_10_9 +
    w_10_10 u * h_10_10 +
    w_11_0 u * h_11_0 +
    w_11_1 u * h_11_1 +
    w_11_2 u * h_11_2 +
    w_11_3 u * h_11_3 +
    w_11_4 u * h_11_4 +
    w_11_5 u * h_11_5 +
    w_11_6 u * h_11_6 +
    w_11_7 u * h_11_7 +
    w_11_8 u * h_11_8 +
    w_11_9 u * h_11_9 +
    w_11_10 u * h_11_10 +
    w_11_11 u * h_11_11 -
    L 0 0 * (adj_0_0 u) -
    L 1 0 * (adj_1_0 u) -
    L 1 1 * (adj_1_1 u) -
    L 2 0 * (adj_2_0 u) -
    L 2 1 * (adj_2_1 u) -
    L 2 2 * (adj_2_2 u) -
    L 3 0 * (adj_3_0 u) -
    L 3 1 * (adj_3_1 u) -
    L 3 2 * (adj_3_2 u) -
    L 3 3 * (adj_3_3 u) -
    L 4 0 * (adj_4_0 u) -
    L 4 1 * (adj_4_1 u) -
    L 4 2 * (adj_4_2 u) -
    L 4 3 * (adj_4_3 u) -
    L 4 4 * (adj_4_4 u) -
    L 5 0 * (adj_5_0 u) -
    L 5 1 * (adj_5_1 u) -
    L 5 2 * (adj_5_2 u) -
    L 5 3 * (adj_5_3 u) -
    L 5 4 * (adj_5_4 u) -
    L 5 5 * (adj_5_5 u) -
    L 6 0 * (adj_6_0 u) -
    L 6 1 * (adj_6_1 u) -
    L 6 2 * (adj_6_2 u) -
    L 6 3 * (adj_6_3 u) -
    L 6 4 * (adj_6_4 u) -
    L 6 5 * (adj_6_5 u) -
    L 6 6 * (adj_6_6 u) -
    L 7 0 * (adj_7_0 u) -
    L 7 1 * (adj_7_1 u) -
    L 7 2 * (adj_7_2 u) -
    L 7 3 * (adj_7_3 u) -
    L 7 4 * (adj_7_4 u) -
    L 7 5 * (adj_7_5 u) -
    L 7 6 * (adj_7_6 u) -
    L 7 7 * (adj_7_7 u) -
    L 8 0 * (adj_8_0 u) -
    L 8 1 * (adj_8_1 u) -
    L 8 2 * (adj_8_2 u) -
    L 8 3 * (adj_8_3 u) -
    L 8 4 * (adj_8_4 u) -
    L 8 5 * (adj_8_5 u) -
    L 8 6 * (adj_8_6 u) -
    L 8 7 * (adj_8_7 u) -
    L 8 8 * (adj_8_8 u) -
    L 9 0 * (adj_9_0 u) -
    L 9 1 * (adj_9_1 u) -
    L 9 2 * (adj_9_2 u) -
    L 9 3 * (adj_9_3 u) -
    L 9 4 * (adj_9_4 u) -
    L 9 5 * (adj_9_5 u) -
    L 9 6 * (adj_9_6 u) -
    L 9 7 * (adj_9_7 u) -
    L 9 8 * (adj_9_8 u) -
    L 9 9 * (adj_9_9 u) -
    L 10 0 * (adj_10_0 u) -
    L 10 1 * (adj_10_1 u) -
    L 10 2 * (adj_10_2 u) -
    L 10 3 * (adj_10_3 u) -
    L 10 4 * (adj_10_4 u) -
    L 10 5 * (adj_10_5 u) -
    L 10 6 * (adj_10_6 u) -
    L 10 7 * (adj_10_7 u) -
    L 10 8 * (adj_10_8 u) -
    L 10 9 * (adj_10_9 u) -
    L 10 10 * (adj_10_10 u) -
    L 11 0 * (adj_11_0 u) -
    L 11 1 * (adj_11_1 u) -
    L 11 2 * (adj_11_2 u) -
    L 11 3 * (adj_11_3 u) -
    L 11 4 * (adj_11_4 u) -
    L 11 5 * (adj_11_5 u) -
    L 11 6 * (adj_11_6 u) -
    L 11 7 * (adj_11_7 u) -
    L 11 8 * (adj_11_8 u) -
    L 11 9 * (adj_11_9 u) -
    L 11 10 * (adj_11_10 u) -
    L 11 11 * (adj_11_11 u)

theorem r1 (z : ℂ) (hz : ‖z‖ ≤ 11) (L : ℕ → ℕ → ℂ) (h0 : L 0 0 = 1) (hO : off z L) (hD : diagonal z L) : L 11 11 ≠ 0 := by
  let u : ℂ := z/11
  have he : 11*u = z := by unfold u; ring
  have hn : ‖u‖ ≤ 1 := by dsimp [u]; rw [norm_div]; norm_num <;> linarith
  have h := eliminate u L h0 (he.symm ▸ hO) (he.symm ▸ hD)
  intro hzero
  rw [hzero,mul_zero,first] at h
  exact (WastlundSquareSchurRank11.closed_disk u hn) ((mul_eq_zero.mp h.symm).resolve_left (by norm_num))

end WastlundSquareClear11
