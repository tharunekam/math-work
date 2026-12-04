import Mathlib

namespace MathFleetLocalProfileCover
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- A weak linear region with an exact two-profile cover. -/
def Region (w : Fin 16 → ℝ) : Prop :=
  (w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15) ≤ (0:ℝ) ∧
  (-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15)) ≤ (0:ℝ) ∧
  (-(w 0) + -(w 1) + -(w 2) + w 8) ≤ (0:ℝ) ∧
  (w 0 + w 1 + w 7 + w 9) ≤ (5429/25000:ℝ) ∧
  (w 0 + w 1 + w 12) ≤ (5429/25000:ℝ) ∧
  (w 1 + w 10 + w 12) ≤ (5429/25000:ℝ) ∧
  (w 2 + w 9 + w 13) ≤ (5429/25000:ℝ) ∧
  (w 3 + w 5 + w 11 + w 14) ≤ (5429/25000:ℝ) ∧
  (w 5 + w 6 + w 11 + w 14) ≤ (5429/25000:ℝ) ∧
  (w 12 + w 15) ≤ (5429/25000:ℝ) ∧
  ((1/2:ℝ)*w 0 + w 9 + w 14) ≤ (3/20:ℝ) ∧
  (w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14) ≤ (1/2:ℝ) ∧
  (w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13) ≤ (40651/350000:ℝ) ∧
  ((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9)) ≤ (-83343/475000:ℝ) ∧
  (-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12)) ≤ (-1/2:ℝ) ∧
  ((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14) ≤ (-118727/1700000:ℝ)

def Cap0 (w : Fin 16 → ℝ) : Prop :=
  61 ≤ 1000*w 4 ∧ 32 ≤ 1000*w 7 ∧ 67 ≤ 1000*w 8 ∧ 100 ≤ 1000*w 9 ∧ 187 ≤ 1000*w 11 ∧ 53 ≤ 1000*w 13

def Cap1 (w : Fin 16 → ℝ) : Prop :=
  10 ≤ 1000*w 3 ∧ 49 ≤ 1000*w 4 ∧ 10 ≤ 1000*w 6 ∧ 25 ≤ 1000*w 7 ∧ 61 ≤ 1000*w 8 ∧ 101 ≤ 1000*w 9 ∧ 183 ≤ 1000*w 11 ∧ 61 ≤ 1000*w 13

private theorem leaf_2 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 3) ≤ (1/100:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((5150000/2627:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (12825000/2627:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (6075000/2627:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (3375000/2627:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (9450000/2627:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (4225000/2627:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (6075000/2627:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (3375000/2627:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (3375000/2627:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (11900000/2627:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (5225000/2627:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (4225000/2627:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (8525000/2627:ℝ)*((61/1000:ℝ)-(w 4)) + (4300000/2627:ℝ)*((1/100:ℝ)-(w 3)) + (25000/37:ℝ)*((0:ℝ)-(-(w 5))) + (4225000/2627:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-8525000/2627:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_3 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 4) ≤ (49/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((275000/3897:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (1287500/7361:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (612500/7361:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (25000/22083:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (1000000/22083:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (2862500/22083:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (7675000/66249:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (612500/7361:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (1000000/22083:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (1000000/22083:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (10675000/66249:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (4750000/66249:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (3837500/66249:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (7675000/66249:ℝ)*((49/1000:ℝ)-(w 4)) + (612500/7361:ℝ)*((0:ℝ)-(-(w 5))) + (3837500/66249:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-7675000/66249:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_4 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 6) ≤ (1/100:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((5150000/2627:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (12825000/2627:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (6075000/2627:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (3375000/2627:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (9450000/2627:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (8525000/2627:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (25000/37:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (3375000/2627:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (3375000/2627:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (11900000/2627:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (5225000/2627:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (4225000/2627:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (8525000/2627:ℝ)*((61/1000:ℝ)-(w 4)) + (4300000/2627:ℝ)*((1/100:ℝ)-(w 6)) + (25000/37:ℝ)*((0:ℝ)-(-(w 5))) + (4225000/2627:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-8525000/2627:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_5 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 7) ≤ (1/40:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((650000/16807:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (25000/16807:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (1275000/16807:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (25000/343:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (25000/16807:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (1250000/16807:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (650000/16807:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (275000/2401:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (25000/16807:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (50000/16807:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (100000/2401:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (1300000/16807:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (625000/16807:ℝ)*((61/1000:ℝ)-(w 4)) + (1950000/16807:ℝ)*((1/40:ℝ)-(w 7)) + (1950000/16807:ℝ)*((0:ℝ)-(-(w 5))) + (1325000/16807:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-650000/16807:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_6 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 8) ≤ (61/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((8500000/1431443:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (8500000/1431443:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (8500000/1431443:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (8500000/1431443:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (22950000/1431443:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (80750000/4294329:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (8500000/1431443:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (11900000/4294329:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (8500000/1431443:ℝ)*((61/1000:ℝ)-(w 4)) + (131750000/4294329:ℝ)*((61/1000:ℝ)-(w 8)) + (11475000/1431443:ℝ)*((1/5:ℝ)-(w 11)) + (80750000/4294329:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h5)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11)))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-8500000/1431443:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_7 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 9) ≤ (101/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((10000/409:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (77500/409:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (52500/5317:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (10000/409:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (182500/5317:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (20000/409:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (10000/409:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (10000/409:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (1085000/5317:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (47500/409:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (20000/409:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (20000/409:ℝ)*((61/1000:ℝ)-(w 4)) + (695000/5317:ℝ)*((101/1000:ℝ)-(w 9)) + (20000/409:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-20000/409:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_8 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 11) ≤ (183/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((1868300000/12212393:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (733125000/12212393:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (1699150000/12212393:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (733125000/12212393:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (1364675000/12212393:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (2097800000/12212393:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (1135175000/12212393:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (800700000/12212393:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (1469650000/12212393:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (1695750000/12212393:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (1469650000/12212393:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (1067600000/12212393:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (402050000/12212393:ℝ)*((61/1000:ℝ)-(w 4)) + (2604825000/12212393:ℝ)*((183/1000:ℝ)-(w 11)) + (733125000/12212393:ℝ)*((0:ℝ)-(-(w 5))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5)))))
  have ht : t = (-1135175000/12212393:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_9 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 4) ≤ (61/1000:ℝ))
    (hp1 : (w 13) ≤ (61/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((12500/117:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (12500/117:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (12500/117:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (12500/117:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (12500/117:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (12500/117:ℝ)*((61/1000:ℝ)-(w 4)) + (12500/117:ℝ)*((61/1000:ℝ)-(w 13)) + (12500/117:ℝ)*((0:ℝ)-(-(w 5))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5)))))
  have ht : t = (-12500/117:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_10 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 7) ≤ (4/125:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((5000:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (2500:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (2500:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (7500:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (7500:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (2500:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (7500:ℝ)*((5429/25000:ℝ)-(w 5 + w 6 + w 11 + w 14)) + (7500:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (10000:ℝ)*((4/125:ℝ)-(w 7)) + (10000:ℝ)*((0:ℝ)-(-(w 5))) + (2500:ℝ)*((1/5:ℝ)-(w 11)) + (2500:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h8))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11)))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-2500:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_11 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 8) ≤ (67/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((221000000/28212797:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (221000000/28212797:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (442000000/28212797:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (204000000/28212797:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (221000000/28212797:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (442000000/28212797:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (300050000/28212797:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (238000000/28212797:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (726750000/28212797:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (459000000/28212797:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (222700000/28212797:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (1185750000/28212797:ℝ)*((67/1000:ℝ)-(w 8)) + (459000000/28212797:ℝ)*((0:ℝ)-(-(w 1))) + (221000000/28212797:ℝ)*((0:ℝ)-(-(w 5))) + (405025000/28212797:ℝ)*((1/5:ℝ)-(w 11)) + (12750000/688117:ℝ)*((0:ℝ)-(-(w 14))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 1))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11)))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 14)))))
  have ht : t = (-221000000/28212797:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_12 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 9) ≤ (1/10:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((975000/30259:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (9100000/30259:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (200000/30259:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (1950000/30259:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (200000/30259:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (975000/30259:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (1950000/30259:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (10850000/30259:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (6175000/30259:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (2925000/30259:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (6950000/30259:ℝ)*((1/10:ℝ)-(w 9)) + (1950000/30259:ℝ)*((0:ℝ)-(-(w 1))) + (975000/30259:ℝ)*((0:ℝ)-(-(w 5))) + (975000/30259:ℝ)*((0:ℝ)-(-(w 6))) + (1950000/30259:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h1)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 1))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 6))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-975000/30259:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_13 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 11) ≤ (187/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((399500000/298751:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (199750000/298751:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (517437500/298751:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 8)) + (199750000/298751:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (345312500/298751:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 12)) + (545062500/298751:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (199750000/298751:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (201025000/298751:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (27625000/298751:ℝ)*((1/2:ℝ)-(w 0 + w 6 + w 7 + w 9 + w 11 + w 13 + w 14)) + (371875000/298751:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (545062500/298751:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (371875000/298751:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (170850000/298751:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (672137500/298751:ℝ)*((187/1000:ℝ)-(w 11)) + (199750000/298751:ℝ)*((0:ℝ)-(-(w 5))))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h4))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h11))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5)))))
  have ht : t = (-199750000/298751:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

private theorem leaf_14 (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1)
    (hp0 : (w 13) ≤ (53/1000:ℝ))
    : False := by
  rcases hr with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  let t : ℝ := ((658750000/28779:ℝ)*((0:ℝ)-(w 8 + -(w 9) + w 10 + -(w 11) + w 12 + -(w 13) + -(w 14) + w 15)) + (146625000/9593:ℝ)*((0:ℝ)-(-(w 0) + -(w 1) + -(w 2) + w 4 + w 5 + w 6 + w 8 + -(w 10) + w 11 + -(w 12) + -(w 15))) + (146625000/9593:ℝ)*((5429/25000:ℝ)-(w 0 + w 1 + w 7 + w 9)) + (221000000/28779:ℝ)*((5429/25000:ℝ)-(w 1 + w 10 + w 12)) + (403750000/28779:ℝ)*((5429/25000:ℝ)-(w 2 + w 9 + w 13)) + (146625000/9593:ℝ)*((5429/25000:ℝ)-(w 3 + w 5 + w 11 + w 14)) + (221000000/28779:ℝ)*((5429/25000:ℝ)-(w 12 + w 15)) + (366350000/28779:ℝ)*((3/20:ℝ)-((1/2:ℝ)*w 0 + w 9 + w 14)) + (476000000/28779:ℝ)*((40651/350000:ℝ)-(w 0 + w 1 + w 2 + (1/14:ℝ)*w 12 + (1/14:ℝ)*w 13)) + (403750000/28779:ℝ)*((-83343/475000:ℝ)-((12/19:ℝ)*w 6 + (12/19:ℝ)*w 7 + -(w 8) + -(w 9))) + (85000000/9593:ℝ)*((-1/2:ℝ)-(-(w 6) + -(w 7) + -(w 8) + -(w 11) + -(w 12))) + (292400000/28779:ℝ)*((-118727/1700000:ℝ)-((-3/4:ℝ)*w 0 + w 9 + (-3/4:ℝ)*w 11 + w 14)) + (660875000/28779:ℝ)*((53/1000:ℝ)-(w 13)) + (257125000/28779:ℝ)*((0:ℝ)-(-(w 1))) + (146625000/9593:ℝ)*((0:ℝ)-(-(w 5))) + (693175000/28779:ℝ)*((1/5:ℝ)-(w 11)))
  have ht0 : 0 ≤ t := by
    exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h0)) (mul_nonneg (by norm_num) (sub_nonneg.mpr h1))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h3))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h5))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h6))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h7))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h9))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h10))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h12))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h13))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h14))) (mul_nonneg (by norm_num) (sub_nonneg.mpr h15))) (mul_nonneg (by norm_num) (sub_nonneg.mpr hp0))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 1))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (neg_nonpos.mpr (hw 5))))) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hu 11))))
  have ht : t = (-146625000/9593:ℝ)*((w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15)-1)-1 := by
    dsimp only [t]
    ring
  rw [ht,hs] at ht0
  norm_num at ht0

theorem region_covered (w : Fin 16 → ℝ)
    (hr : Region w) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ (1:ℝ)/5)
    (hs : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 + w 14 + w 15) = 1) : Cap0 w ∨ Cap1 w := by
  by_cases h4 : 61 ≤ 1000*w 4
  · left
    refine ⟨h4,?_,?_,?_,?_,?_⟩
    · by_contra hbad
      apply leaf_10 w hr hw hu hs
      linarith only [hbad]
    · by_contra hbad
      apply leaf_11 w hr hw hu hs
      linarith only [hbad]
    · by_contra hbad
      apply leaf_12 w hr hw hu hs
      linarith only [hbad]
    · by_contra hbad
      apply leaf_13 w hr hw hu hs
      linarith only [hbad]
    · by_contra hbad
      apply leaf_14 w hr hw hu hs
      linarith only [hbad]
  · right
    have hp0 : w 4 ≤ (61:ℝ)/1000 := by linarith only [h4]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · by_contra hbad
      apply leaf_2 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_3 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_4 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_5 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_6 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_7 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_8 w hr hw hu hs hp0
      linarith only [hbad]
    · by_contra hbad
      apply leaf_9 w hr hw hu hs hp0
      linarith only [hbad]

end MathFleetLocalProfileCover
