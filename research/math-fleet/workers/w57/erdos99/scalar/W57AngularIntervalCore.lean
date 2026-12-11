import Mathlib

namespace W57.AngularIntervalCore

/-- Two touching terminals cannot share their neutral unit contact:
their putative opposite diameter partners are farther apart than D. -/
theorem opposite_neutral_partners {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p y u : E) (D : ℝ) (hu : ‖u‖ = 1)
    (hpy : p - y = u) (hD : 1 < D) :
    D < ‖(p - D • u) - (y + D • u)‖ := by
  have he : (p - D • u) - (y + D • u) = (1 - 2*D) • u := by
    calc
      _ = (p-y) - (D • u + D • u) := by abel
      _ = (1 - 2*D) • u := by
        rw [hpy, ← add_smul, sub_smul, one_smul, two_mul]
  rw [he, norm_smul, hu, mul_one, Real.norm_eq_abs,
    abs_of_neg (show 1-2*D < 0 by linarith)]
  linarith

/-- At a neutral unit contact exactly one endpoint moves, with unit
tangential velocity and acceleration of magnitude 3/4 toward the anchor. -/
theorem neutral_unit_coefficient (s a : ℝ) (hs : s = 1)
    (ha : a = -(3/4)) : 0 < s+a := by
  linarith

/-- The neutral diameter coefficient is negative even with two moving
endpoints; k is the number of moved endpoints. -/
theorem neutral_diameter_coefficient (D k s : ℝ) (hD : 8/3 < D)
    (hk : 0 < k) (hs : s ≤ 2*k) :
    s-(3/4)*D*k < 0 := by
  have h := mul_pos (show 0 < (3/4:ℝ)*D-2 by linarith) hk
  nlinarith only [h, hs]

/-- Explicit small-time bound for a positive quadratic leading coefficient,
without assumptions on cubic or quartic remainder signs. -/
theorem positive_quadratic_tail (b c d : ℝ) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      0 < b*t^2+c*t^3+d*t^4 := by
  let M : ℝ := |c|+|d|+1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (b/(2*M)), lt_min (by norm_num) (div_pos hb (by positivity)), ?_⟩
  intro t ht htδ
  have ht1 : t < 1 := lt_of_lt_of_le htδ (min_le_left _ _)
  have htb : t < b/(2*M) := lt_of_lt_of_le htδ (min_le_right _ _)
  have hMt : t*(2*M) < b := (lt_div_iff₀ (by positivity)).mp htb
  have hct := mul_le_mul_of_nonneg_right (neg_abs_le c) ht.le
  have hdt := mul_le_mul_of_nonneg_right (neg_abs_le d) (sq_nonneg t)
  have htt : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (show 0 ≤ 1-t by linarith)]
  have hdtt := mul_le_mul_of_nonneg_left htt (abs_nonneg d)
  have hpos : 0 < b+c*t+d*t^2 := by
    dsimp [M] at hMt
    nlinarith only [hMt, hct, hdt, hdtt, ht, hb]
  calc
    0 < t^2*(b+c*t+d*t^2) := mul_pos (pow_pos ht 2) hpos
    _ = b*t^2+c*t^3+d*t^4 := by ring

theorem negative_quadratic_tail (b c d : ℝ) (hb : b < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      b*t^2+c*t^3+d*t^4 < 0 := by
  obtain ⟨δ,hδ,h⟩ := positive_quadratic_tail (-b) (-c) (-d) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ
  have h' := h t ht htδ
  linarith only [h']

#print axioms opposite_neutral_partners
#print axioms neutral_unit_coefficient
#print axioms neutral_diameter_coefficient
#print axioms positive_quadratic_tail
#print axioms negative_quadratic_tail

end W57.AngularIntervalCore
