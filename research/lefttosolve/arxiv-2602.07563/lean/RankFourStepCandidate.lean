import Mathlib

/-!
# Rank-four zero-free disk for the Wästlund recurrence
Exact H2 proposition in proposed upstream reduction arxiv-2602.07563.R1.
The proof establishes the stronger closed rank-four numerator radius
43mn/160 for all real m,n ≥ 4. Numeric discrepancy coefficients are those of
Korea Superintelligence Labs / Machina Mathematica, Ideosphere v2,
Definition 2.3 and Theorem 4.1. The 49 separator certificates below are
derived directly from the original recurrence.
-/
noncomputable section

namespace WastlundRankFourRecurrence

/-- Product of the four diagonal endpoint factors in the rank-four recurrence. -/
def horizon (n : ℂ) : ℂ := (n - 3) * (n - 2) * (n - 1) * n

/-- Product of the ten off-diagonal factors, in row-major order. -/
def denominator (m n z : ℂ) : ℂ :=
  let h1 : ℂ := n - 3
  let h2 : ℂ := n - 2
  let h3 : ℂ := n - 1
  let h4 : ℂ := n
  (m * h1 - 1 * z) * (m * h2 - 2 * z) * ((m - 1) * h2 - 1 * z) * (m * h3 - 3 * z) * ((m - 1) * h3 - 2 * z) * ((m - 2) * h3 - 1 * z) * (m * h4 - 4 * z) * ((m - 1) * h4 - 3 * z) * ((m - 2) * h4 - 2 * z) * ((m - 3) * h4 - 1 * z)

/-- Fraction-free numerator. Each predecessor numerator is multiplied by its
edge coefficient and by the diagonal factors strictly between the two cells. -/
def forwardNumerator (m n z : ℂ) : ℂ :=
  let h1 : ℂ := n - 3
  let h2 : ℂ := n - 2
  let h3 : ℂ := n - 1
  let h4 : ℂ := n
  let d10 : ℂ := m * h1 - 1 * z
  let d11 : ℂ := h1
  let d20 : ℂ := m * h2 - 2 * z
  let d21 : ℂ := (m - 1) * h2 - 1 * z
  let d22 : ℂ := h2
  let d30 : ℂ := m * h3 - 3 * z
  let d31 : ℂ := (m - 1) * h3 - 2 * z
  let d32 : ℂ := (m - 2) * h3 - 1 * z
  let d33 : ℂ := h3
  let d40 : ℂ := m * h4 - 4 * z
  let d41 : ℂ := (m - 1) * h4 - 3 * z
  let d42 : ℂ := (m - 2) * h4 - 2 * z
  let d43 : ℂ := (m - 3) * h4 - 1 * z
  let d44 : ℂ := h4
  let n00 : ℂ := 1
  let n10 : ℂ := h1 * (1) * n00
  let n11 : ℂ := z * (1) * n10 + h1 * (d10) * n00
  let n20 : ℂ := h2 * (d11) * n10
  let n21 : ℂ := h2 * (d20) * n11 + ((2 * (m - 1) * z) * (1) * n20 + ((m - 1) * h2) * (d11 * d20) * n10)
  let n22 : ℂ := z * (1) * n21 + h2 * (d20 * d21) * n11
  let n30 : ℂ := h3 * (d21 * d22) * n20
  let n31 : ℂ := h3 * (d22 * d30) * n21 + ((3 * (m - 1) * z) * (1) * n30 + ((m - 1) * h3) * (d21 * d22 * d30) * n20)
  let n32 : ℂ := h3 * (d30 * d31) * n22 + ((2 * (m - 2) * z) * (1) * n31 + ((m - 2) * h3) * (d22 * d30 * d31) * n21)
  let n33 : ℂ := z * (1) * n32 + h3 * (d30 * d31 * d32) * n22
  let n40 : ℂ := h4 * (d31 * d32 * d33) * n30
  let n41 : ℂ := h4 * (d32 * d33 * d40) * n31 + ((4 * (m - 1) * z) * (1) * n40 + ((m - 1) * h4) * (d31 * d32 * d33 * d40) * n30)
  let n42 : ℂ := h4 * (d33 * d40 * d41) * n32 + ((3 * (m - 2) * z) * (1) * n41 + ((m - 2) * h4) * (d32 * d33 * d40 * d41) * n31)
  let n43 : ℂ := h4 * (d40 * d41 * d42) * n33 + ((2 * (m - 3) * z) * (1) * n42 + ((m - 3) * h4) * (d33 * d40 * d41 * d42) * n32)
  let n44 : ℂ := z * (1) * n43 + h4 * (d40 * d41 * d42 * d43) * n33
  n44

set_option maxHeartbeats 4000000 in
/-- Elimination from the exact natural-index, division-free R1 hypotheses.
No determinant, factor, matching transform, or denominator is assumed nonzero. -/
theorem forwardNumerator_eq (m n : ℕ) (hm : 4 ≤ m) (hn : 4 ≤ n)
    (z : ℂ) (L : ℕ → ℕ → ℂ) (hzero : L 0 0 = 1)
    (hoff : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) * L i j =
        ((n-4+i : ℕ) : ℂ) * L (i-1) j +
          if j = 0 then 0 else ((i-j+1 : ℕ) : ℂ) * ((m-j : ℕ) : ℂ) * z * L i (j-1) +
            ((m-j : ℕ) : ℂ) * ((n-4+i : ℕ) : ℂ) * L (i-1) (j-1))
    (hdiag : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ((n-4+i : ℕ) : ℂ) * L i i =
      z * L i (i-1) + ((n-4+i : ℕ) : ℂ) * L (i-1) (i-1)) :
    (horizon (n : ℂ) * denominator (m : ℂ) (n : ℂ) z) * L 4 4 =
      forwardNumerator (m : ℂ) (n : ℂ) z := by
  let h1 : ℂ := (n : ℂ) - 3
  let h2 : ℂ := (n : ℂ) - 2
  let h3 : ℂ := (n : ℂ) - 1
  let h4 : ℂ := (n : ℂ)
  let d10 : ℂ := (m : ℂ) * h1 - 1 * z
  let d11 : ℂ := h1
  let d20 : ℂ := (m : ℂ) * h2 - 2 * z
  let d21 : ℂ := ((m : ℂ) - 1) * h2 - 1 * z
  let d22 : ℂ := h2
  let d30 : ℂ := (m : ℂ) * h3 - 3 * z
  let d31 : ℂ := ((m : ℂ) - 1) * h3 - 2 * z
  let d32 : ℂ := ((m : ℂ) - 2) * h3 - 1 * z
  let d33 : ℂ := h3
  let d40 : ℂ := (m : ℂ) * h4 - 4 * z
  let d41 : ℂ := ((m : ℂ) - 1) * h4 - 3 * z
  let d42 : ℂ := ((m : ℂ) - 2) * h4 - 2 * z
  let d43 : ℂ := ((m : ℂ) - 3) * h4 - 1 * z
  let d44 : ℂ := h4
  let n00 : ℂ := 1
  let n10 : ℂ := h1 * (1) * n00
  let n11 : ℂ := z * (1) * n10 + h1 * (d10) * n00
  let n20 : ℂ := h2 * (d11) * n10
  let n21 : ℂ := h2 * (d20) * n11 + ((2 * ((m : ℂ) - 1) * z) * (1) * n20 + (((m : ℂ) - 1) * h2) * (d11 * d20) * n10)
  let n22 : ℂ := z * (1) * n21 + h2 * (d20 * d21) * n11
  let n30 : ℂ := h3 * (d21 * d22) * n20
  let n31 : ℂ := h3 * (d22 * d30) * n21 + ((3 * ((m : ℂ) - 1) * z) * (1) * n30 + (((m : ℂ) - 1) * h3) * (d21 * d22 * d30) * n20)
  let n32 : ℂ := h3 * (d30 * d31) * n22 + ((2 * ((m : ℂ) - 2) * z) * (1) * n31 + (((m : ℂ) - 2) * h3) * (d22 * d30 * d31) * n21)
  let n33 : ℂ := z * (1) * n32 + h3 * (d30 * d31 * d32) * n22
  let n40 : ℂ := h4 * (d31 * d32 * d33) * n30
  let n41 : ℂ := h4 * (d32 * d33 * d40) * n31 + ((4 * ((m : ℂ) - 1) * z) * (1) * n40 + (((m : ℂ) - 1) * h4) * (d31 * d32 * d33 * d40) * n30)
  let n42 : ℂ := h4 * (d33 * d40 * d41) * n32 + ((3 * ((m : ℂ) - 2) * z) * (1) * n41 + (((m : ℂ) - 2) * h4) * (d32 * d33 * d40 * d41) * n31)
  let n43 : ℂ := h4 * (d40 * d41 * d42) * n33 + ((2 * ((m : ℂ) - 3) * z) * (1) * n42 + (((m : ℂ) - 3) * h4) * (d33 * d40 * d41 * d42) * n32)
  let n44 : ℂ := z * (1) * n43 + h4 * (d40 * d41 * d42 * d43) * n33
  have cm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega)] <;> norm_num
  have cm2 : ((m - 2 : ℕ) : ℂ) = (m : ℂ) - 2 := by
    rw [Nat.cast_sub (show 2 ≤ m by omega)] <;> norm_num
  have cm3 : ((m - 3 : ℕ) : ℂ) = (m : ℂ) - 3 := by
    rw [Nat.cast_sub (show 3 ≤ m by omega)] <;> norm_num
  have cn1 : ((n - 4 + 1 : ℕ) : ℂ) = h1 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h1] <;> ring
  have cn2 : ((n - 4 + 2 : ℕ) : ℂ) = h2 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h2] <;> ring
  have cn3 : ((n - 4 + 3 : ℕ) : ℂ) = h3 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h3] <;> ring
  have cn4 : ((n - 4 + 4 : ℕ) : ℂ) = h4 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h4] <;> ring
  let p00 : ℂ := 1
  have e00 : p00 * L 0 0 = n00 := by simpa [p00, n00] using hzero
  let p10 : ℂ := p00 * d10
  have r10 : d10 * L 1 0 = h1 * L 0 0 := by
    have raw := hoff 1 (by decide) (by decide) 0 (by decide)
    rw [cn1] at raw
    norm_num [d10] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e10 : p10 * L 1 0 = n10 := by
    calc
      _ = p00 * (d10 * L 1 0) := mul_assoc _ _ _
      _ = h1 * (1) * (p00 * L 0 0) := by
        rw [r10]
        simp only [mul_add, p00, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e00] <;> rfl
  let p11 : ℂ := p10 * d11
  have r11 : d11 * L 1 1 = z * L 1 0 + h1 * L 0 0 := by
    have raw := hdiag 1 (by decide) (by decide)
    rw [cn1] at raw
    norm_num [d11] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e11 : p11 * L 1 1 = n11 := by
    calc
      _ = p10 * (d11 * L 1 1) := mul_assoc _ _ _
      _ = z * (1) * (p10 * L 1 0) + h1 * (d10) * (p00 * L 0 0) := by
        rw [r11]
        simp only [mul_add, p00, p10, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e10, e00] <;> rfl
  let p20 : ℂ := p11 * d20
  have r20 : d20 * L 2 0 = h2 * L 1 0 := by
    have raw := hoff 2 (by decide) (by decide) 0 (by decide)
    rw [cn2] at raw
    norm_num [d20] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e20 : p20 * L 2 0 = n20 := by
    calc
      _ = p11 * (d20 * L 2 0) := mul_assoc _ _ _
      _ = h2 * (d11) * (p10 * L 1 0) := by
        rw [r20]
        simp only [mul_add, p00, p10, p11, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e10] <;> rfl
  let p21 : ℂ := p20 * d21
  have r21 : d21 * L 2 1 = h2 * L 1 1 + ((2 * ((m : ℂ) - 1) * z) * L 2 0 + (((m : ℂ) - 1) * h2) * L 1 0) := by
    have raw := hoff 2 (by decide) (by decide) 1 (by decide)
    rw [cn2, cm1] at raw
    norm_num [d21] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e21 : p21 * L 2 1 = n21 := by
    calc
      _ = p20 * (d21 * L 2 1) := mul_assoc _ _ _
      _ = h2 * (d20) * (p11 * L 1 1) + ((2 * ((m : ℂ) - 1) * z) * (1) * (p20 * L 2 0) + (((m : ℂ) - 1) * h2) * (d11 * d20) * (p10 * L 1 0)) := by
        rw [r21]
        simp only [mul_add, p00, p10, p11, p20, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e11, e20, e10] <;> rfl
  let p22 : ℂ := p21 * d22
  have r22 : d22 * L 2 2 = z * L 2 1 + h2 * L 1 1 := by
    have raw := hdiag 2 (by decide) (by decide)
    rw [cn2] at raw
    norm_num [d22] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e22 : p22 * L 2 2 = n22 := by
    calc
      _ = p21 * (d22 * L 2 2) := mul_assoc _ _ _
      _ = z * (1) * (p21 * L 2 1) + h2 * (d20 * d21) * (p11 * L 1 1) := by
        rw [r22]
        simp only [mul_add, p00, p10, p11, p20, p21, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e21, e11] <;> rfl
  let p30 : ℂ := p22 * d30
  have r30 : d30 * L 3 0 = h3 * L 2 0 := by
    have raw := hoff 3 (by decide) (by decide) 0 (by decide)
    rw [cn3] at raw
    norm_num [d30] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e30 : p30 * L 3 0 = n30 := by
    calc
      _ = p22 * (d30 * L 3 0) := mul_assoc _ _ _
      _ = h3 * (d21 * d22) * (p20 * L 2 0) := by
        rw [r30]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e20] <;> rfl
  let p31 : ℂ := p30 * d31
  have r31 : d31 * L 3 1 = h3 * L 2 1 + ((3 * ((m : ℂ) - 1) * z) * L 3 0 + (((m : ℂ) - 1) * h3) * L 2 0) := by
    have raw := hoff 3 (by decide) (by decide) 1 (by decide)
    rw [cn3, cm1] at raw
    norm_num [d31] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e31 : p31 * L 3 1 = n31 := by
    calc
      _ = p30 * (d31 * L 3 1) := mul_assoc _ _ _
      _ = h3 * (d22 * d30) * (p21 * L 2 1) + ((3 * ((m : ℂ) - 1) * z) * (1) * (p30 * L 3 0) + (((m : ℂ) - 1) * h3) * (d21 * d22 * d30) * (p20 * L 2 0)) := by
        rw [r31]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e21, e30, e20] <;> rfl
  let p32 : ℂ := p31 * d32
  have r32 : d32 * L 3 2 = h3 * L 2 2 + ((2 * ((m : ℂ) - 2) * z) * L 3 1 + (((m : ℂ) - 2) * h3) * L 2 1) := by
    have raw := hoff 3 (by decide) (by decide) 2 (by decide)
    rw [cn3, cm2] at raw
    norm_num [d32] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e32 : p32 * L 3 2 = n32 := by
    calc
      _ = p31 * (d32 * L 3 2) := mul_assoc _ _ _
      _ = h3 * (d30 * d31) * (p22 * L 2 2) + ((2 * ((m : ℂ) - 2) * z) * (1) * (p31 * L 3 1) + (((m : ℂ) - 2) * h3) * (d22 * d30 * d31) * (p21 * L 2 1)) := by
        rw [r32]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e22, e31, e21] <;> rfl
  let p33 : ℂ := p32 * d33
  have r33 : d33 * L 3 3 = z * L 3 2 + h3 * L 2 2 := by
    have raw := hdiag 3 (by decide) (by decide)
    rw [cn3] at raw
    norm_num [d33] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e33 : p33 * L 3 3 = n33 := by
    calc
      _ = p32 * (d33 * L 3 3) := mul_assoc _ _ _
      _ = z * (1) * (p32 * L 3 2) + h3 * (d30 * d31 * d32) * (p22 * L 2 2) := by
        rw [r33]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e32, e22] <;> rfl
  let p40 : ℂ := p33 * d40
  have r40 : d40 * L 4 0 = h4 * L 3 0 := by
    have raw := hoff 4 (by decide) (by decide) 0 (by decide)
    rw [cn4] at raw
    norm_num [d40] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e40 : p40 * L 4 0 = n40 := by
    calc
      _ = p33 * (d40 * L 4 0) := mul_assoc _ _ _
      _ = h4 * (d31 * d32 * d33) * (p30 * L 3 0) := by
        rw [r40]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e30] <;> rfl
  let p41 : ℂ := p40 * d41
  have r41 : d41 * L 4 1 = h4 * L 3 1 + ((4 * ((m : ℂ) - 1) * z) * L 4 0 + (((m : ℂ) - 1) * h4) * L 3 0) := by
    have raw := hoff 4 (by decide) (by decide) 1 (by decide)
    rw [cn4, cm1] at raw
    norm_num [d41] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e41 : p41 * L 4 1 = n41 := by
    calc
      _ = p40 * (d41 * L 4 1) := mul_assoc _ _ _
      _ = h4 * (d32 * d33 * d40) * (p31 * L 3 1) + ((4 * ((m : ℂ) - 1) * z) * (1) * (p40 * L 4 0) + (((m : ℂ) - 1) * h4) * (d31 * d32 * d33 * d40) * (p30 * L 3 0)) := by
        rw [r41]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e31, e40, e30] <;> rfl
  let p42 : ℂ := p41 * d42
  have r42 : d42 * L 4 2 = h4 * L 3 2 + ((3 * ((m : ℂ) - 2) * z) * L 4 1 + (((m : ℂ) - 2) * h4) * L 3 1) := by
    have raw := hoff 4 (by decide) (by decide) 2 (by decide)
    rw [cn4, cm2] at raw
    norm_num [d42] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e42 : p42 * L 4 2 = n42 := by
    calc
      _ = p41 * (d42 * L 4 2) := mul_assoc _ _ _
      _ = h4 * (d33 * d40 * d41) * (p32 * L 3 2) + ((3 * ((m : ℂ) - 2) * z) * (1) * (p41 * L 4 1) + (((m : ℂ) - 2) * h4) * (d32 * d33 * d40 * d41) * (p31 * L 3 1)) := by
        rw [r42]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e32, e41, e31] <;> rfl
  let p43 : ℂ := p42 * d43
  have r43 : d43 * L 4 3 = h4 * L 3 3 + ((2 * ((m : ℂ) - 3) * z) * L 4 2 + (((m : ℂ) - 3) * h4) * L 3 2) := by
    have raw := hoff 4 (by decide) (by decide) 3 (by decide)
    rw [cn4, cm3] at raw
    norm_num [d43] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e43 : p43 * L 4 3 = n43 := by
    calc
      _ = p42 * (d43 * L 4 3) := mul_assoc _ _ _
      _ = h4 * (d40 * d41 * d42) * (p33 * L 3 3) + ((2 * ((m : ℂ) - 3) * z) * (1) * (p42 * L 4 2) + (((m : ℂ) - 3) * h4) * (d33 * d40 * d41 * d42) * (p32 * L 3 2)) := by
        rw [r43]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e33, e42, e32] <;> rfl
  let p44 : ℂ := p43 * d44
  have r44 : d44 * L 4 4 = z * L 4 3 + h4 * L 3 3 := by
    have raw := hdiag 4 (by decide) (by decide)
    rw [cn4] at raw
    norm_num [d44] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e44 : p44 * L 4 4 = n44 := by
    calc
      _ = p43 * (d44 * L 4 4) := mul_assoc _ _ _
      _ = z * (1) * (p43 * L 4 3) + h4 * (d40 * d41 * d42 * d43) * (p33 * L 3 3) := by
        rw [r44]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e43, e33] <;> rfl
  have hp : horizon (n : ℂ) * denominator (m : ℂ) (n : ℂ) z = p44 := by
    dsimp only [horizon, denominator, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, p44, d10, d11, d20, d21, d22, d30, d31, d32, d33, d40, d41, d42, d43, d44, h1, h2, h3, h4]
    simp only [one_mul] <;> ac_rfl
  rw [hp]
  exact e44

end WastlundRankFourRecurrence

namespace WastlundRankFourFormula

open WastlundRankFourRecurrence

/-! Fraction-free interface between Wästlund's fourteen rank-four equations
and the degree-six numerator of KSL/Machina Mathematica, Ideosphere v2
(2026-09-07), Definition 2.3 and Theorem 4.1. Their three tabulated
coefficient arrays are evaluated below by Horner's rule. This module proves
the recurrence identification, not their polynomial zero-free theorem. -/

def g2 (m n : ℂ) : ℂ :=
  m^2 * n^2 * (((-288) + n * (1032 + n * ((-1500) + n * (1080 + n * ((-372) + n * 48))))) + m * ((1032 + n * ((-3680) + n * (5306 + n * ((-3786) + n * (1294 + n * (-166)))))) + m * (((-1500) + n * (5306 + n * ((-7548) + n * (5303 + n * ((-1788) + n * 227))))) + m * ((1080 + n * ((-3786) + n * (5303 + n * ((-3658) + n * (1213 + n * (-152)))))) + m * (((-372) + n * (1294 + n * ((-1788) + n * (1213 + n * ((-396) + n * 49))))) + m * (48 + n * ((-166) + n * (227 + n * ((-152) + n * (49 + n * (-6)))))))))))

def g3 (m n : ℂ) : ℂ :=
  m^1 * n^1 * (((-288) + n * (672 + n * ((-120) + n * ((-600) + n * (408 + n * (-72)))))) + m * ((672 + n * ((-884) + n * ((-2090) + n * (4130 + n * ((-2182) + n * 354))))) + m * (((-120) + n * ((-2090) + n * (7997 + n * ((-9407) + n * (4267 + n * (-647)))))) + m * (((-600) + n * (4130 + n * ((-9407) + n * (9092 + n * ((-3757) + n * 542))))) + m * ((408 + n * ((-2182) + n * (4267 + n * ((-3757) + n * (1469 + n * (-205)))))) + m * ((-72) + n * (354 + n * ((-647) + n * (542 + n * ((-205) + n * 28))))))))))

def g4 (m n : ℂ) : ℂ :=
  m^1 * n^1 * ((288 + n * (480 + n * ((-1560) + n * (960 + n * (-168))))) + m * ((480 + n * ((-4312) + n * (6772 + n * ((-3512) + n * 572)))) + m * (((-1560) + n * (6772 + n * ((-8732) + n * (4172 + n * (-652))))) + m * ((960 + n * ((-3512) + n * (4172 + n * ((-1912) + n * 292)))) + m * ((-168) + n * (572 + n * ((-652) + n * (292 + n * (-44)))))))))

def falling (m n : ℂ) : ℂ :=
  m*(m-1)*(m-2)*(m-3)*n*(n-1)*(n-2)*(n-3)

def jansonRaw (m n z : ℂ) : ℂ :=
  (m*n-3*z)*(m*(n-1)-2*z)*(m*(n-2)-z)*
  ((m-1)*n-2*z)*((m-1)*(n-1)-z)*((m-2)*n-z)

/-- Delta times the published normalized numerator. -/
def rawNumerator (m n z : ℂ) : ℂ :=
  falling m n * jansonRaw m n z +
    g2 m n * z^2 + g3 m n * z^3 + g4 m n * z^4 + (22*falling m n)*z^5

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
theorem numerator_identity (m n z : ℂ) :
    forwardNumerator m n z = horizon n * rawNumerator m n z := by
  unfold forwardNumerator horizon rawNumerator falling jansonRaw g2 g3 g4
  ring

end WastlundRankFourFormula

namespace WastlundRankFourTransfer

open WastlundRankFourFormula WastlundRankFourRecurrence

/-- Normalized polynomial: the denominator at zero is the published Delta. -/
def normalized (m n z : ℂ) : ℂ := rawNumerator m n z / denominator m n 0

/-- Exact algebraic hypothesis of canonical reduction R1 at rank four. -/
def recurrenceNonzero : Prop :=
  ∀ m n : ℕ, 4 ≤ m → 4 ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / 4 →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - 4 + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          ((n - 4 + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L 4 4 ≠ 0

/-- Transfer closed-disk polynomial nonvanishing to R1's open-disk conclusion.
This theorem does not assume a solution of the ghost integral recurrence. -/
theorem transfer (hp : ∀ m n : ℕ, 4 ≤ m → 4 ≤ n → ∀ z : ℂ,
    ‖z‖ ≤ ((m : ℝ)*n)/4 → normalized m n z ≠ 0) : recurrenceNonzero := by
  intro m n hm hn z hz L h00 hoff hdiag hzero
  have hN := forwardNumerator_eq m n hm hn z L h00 hoff hdiag
  rw [numerator_identity, hzero, mul_zero] at hN
  have h1 : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have h2 : (n : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 2 by omega))
  have h3 : (n : ℂ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 3 by omega))
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hh : horizon (n : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h2) h1) h0
  have hnraw : rawNumerator (m:ℂ) (n:ℂ) z = 0 :=
    (mul_eq_zero.mp hN.symm).resolve_left hh
  exact hp m n hm hn z hz.le (by simp [normalized, hnraw])

end WastlundRankFourTransfer

namespace WastlundRankFourMobius

/-- Disk automorphism taking `1/2` to zero. -/
def diskMap (v : ℂ) : ℂ := (2 * v - 1) / (2 - v)

theorem denominator_ne_zero {v : ℂ} (hv : ‖v‖ ≤ 1) : 2 - v ≠ 0 := by
  intro he
  have h : v = 2 := (sub_eq_zero.mp he).symm
  rw [h] at hv
  norm_num at hv

theorem diskMap_norm_le {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖diskMap v‖ ≤ 1 := by
  have hs : ‖v‖ ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (norm_nonneg v) (show (0 : ℝ) ≤ 1 by norm_num)).mpr hv
  have hid : ‖2 - v‖ ^ 2 - ‖2 * v - 1‖ ^ 2 = 3 * (1 - ‖v‖ ^ 2) := by
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im] <;> ring
  have hsq : ‖2 * v - 1‖ ^ 2 ≤ ‖2 - v‖ ^ 2 := by linarith
  rw [diskMap, norm_div, div_le_one (norm_pos_iff.mpr (denominator_ne_zero hv))]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem inverse_denominator_ne_zero {v : ℂ} (hv : ‖v‖ ≤ 1) : 2 + diskMap v ≠ 0 := by
  have hd := denominator_ne_zero hv
  have hprod : (2 + diskMap v) * (2 - v) = 3 := by
    unfold diskMap
    field_simp [hd] <;> ring
  intro he
  rw [he, zero_mul] at hprod
  norm_num at hprod

theorem diskMap_identity {v : ℂ} (hv : ‖v‖ ≤ 1) :
    v * (2 + diskMap v) = 1 + 2 * diskMap v := by
  unfold diskMap
  field_simp [denominator_ne_zero hv] <;> ring

/-- Normalization of the physical rank-four argument at radius `43/40`. -/
def normalized (m n : ℝ) (z : ℂ) : ℂ := 160 * z / (43 * (m : ℂ) * (n : ℂ))

theorem normalized_norm_le {m n : ℝ} (hm : 0 < m) (hn : 0 < n) {z : ℂ}
    (hz : ‖z‖ ≤ (43 / 160 : ℝ) * m * n) : ‖normalized m n z‖ ≤ 1 := by
  have hd : 0 < 43 * m * n := by positivity
  have he : ‖normalized m n z‖ = 160 * ‖z‖ / (43 * m * n) := by
    norm_num [normalized, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hm, abs_of_pos hn]
  rw [he, div_le_one hd]
  nlinarith [hz]

/-- The closed physical disk maps to the closed unit disk and the two
arguments obey a polynomial identity with the denominators cleared. -/
theorem physical_disk {m n : ℝ} (hm : 0 < m) (hn : 0 < n) {z : ℂ}
    (hz : ‖z‖ ≤ (43 / 160 : ℝ) * m * n) :
    let v := normalized m n z
    let w := diskMap v
    ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ 2 - v ≠ 0 ∧ 2 + w ≠ 0 ∧
      160 * z * (2 + w) = 43 * (m : ℂ) * (n : ℂ) * (1 + 2 * w) := by
  dsimp only
  have hv := normalized_norm_le hm hn hz
  refine ⟨hv, diskMap_norm_le hv, denominator_ne_zero hv, inverse_denominator_ne_zero hv, ?_⟩
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hscale : 43 * (m : ℂ) * (n : ℂ) * normalized m n z = 160 * z := by
    unfold normalized
    field_simp [hmc, hnc] <;> ring
  calc
    _ = (43 * (m : ℂ) * (n : ℂ) * normalized m n z) *
        (2 + diskMap (normalized m n z)) := by rw [hscale]
    _ = (43 * (m : ℂ) * (n : ℂ)) *
        (normalized m n z * (2 + diskMap (normalized m n z))) := mul_assoc _ _ _
    _ = _ := by rw [diskMap_identity hv]

end WastlundRankFourMobius

open scoped BigOperators

namespace WastlundRankFourSeparator

/-- The coefficient sextic in a common basis centered at the disk endpoint. -/
def shape (a b : ℝ) (c : Fin 5 → ℝ) (w : ℂ) : ℂ :=
  (a : ℂ) + (1-w) * ((b : ℂ) + ∑ j, (c j : ℂ) * w^(j.val+1))

private theorem inverse_re {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    (1/2 : ℝ) ≤ ((1-w)⁻¹).re := by
  have hd : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr
    (sub_ne_zero.mpr (Ne.symm hne))
  have hw' : Complex.normSq w ≤ 1 := by
    rw [← Complex.sq_norm]
    simpa using (pow_le_pow_left₀ (norm_nonneg w) hw 2)
  rw [Complex.inv_re, le_div_iff₀ hd]
  rw [Complex.normSq_apply] at hw'
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  nlinarith

/-- A certified piece lies in the common open half-plane after division by
the same nonzero factor for every piece. The closed unit disk is allowed. -/
theorem separator_re {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1)
    (a b : ℝ) (c : Fin 5 → ℝ) (ha : 0 < a)
    (hgap : (∑ j, |c j|) < a/2+b) :
    0 < (shape a b c w / (1-w)).re := by
  let T : ℂ := ∑ j, (c j : ℂ) * w^(j.val+1)
  have hT : ‖T‖ ≤ ∑ j, |c j| := by
    calc
      _ ≤ ∑ j : Fin 5, ‖(c j : ℂ) * w^(j.val+1)‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have hp : ‖w‖^(j.val+1) ≤ 1 := by
          simpa using (pow_le_pow_left₀ (norm_nonneg w) hw (j.val+1))
        rw [norm_mul, norm_pow]
        simpa [Real.norm_eq_abs] using
          (mul_le_mul_of_nonneg_left hp (norm_nonneg (c j : ℂ)))
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm T).trans hT)).1
  have he : shape a b c w / (1-w) = (a : ℂ) * (1-w)⁻¹ + ((b : ℂ) + T) := by
    change ((a : ℂ)+(1-w)*((b : ℂ)+T))/(1-w) = _
    field_simp [sub_ne_zero.mpr (Ne.symm hne)] <;> ring
  rw [he]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hscale := mul_le_mul_of_nonneg_left (inverse_re hw hne) ha.le
  linarith

/-- Nonnegative real weights, at least one positive, preserve nonvanishing
of the sum on the whole closed disk, including the separator's endpoint. -/
theorem weighted_ne_zero {ι : Type*} [Fintype ι] (weight a b : ι → ℝ)
    (c : ι → Fin 5 → ℝ) (hweight : ∀ i, 0 ≤ weight i)
    (hpos : ∃ i, 0 < weight i) (ha : ∀ i, 0 < a i)
    (hgap : ∀ i, (∑ j, |c i j|) < a i/2+b i)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    (∑ i, (weight i : ℂ) * shape (a i) (b i) (c i) w) ≠ 0 := by
  classical
  have positive (F : ι → ℂ) (hF : ∀ i, 0 < (F i).re) :
      0 < (∑ i, (weight i : ℂ) * F i).re := by
    rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hweight i) (hF i).le)
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_univ _, mul_pos hi (hF i)⟩
  by_cases h : w = 1
  · subst w
    intro hz
    have hp := positive (fun i => shape (a i) (b i) (c i) 1)
      (fun i => by simpa [shape] using ha i)
    rw [hz, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  · intro hz
    have hp := positive (fun i => shape (a i) (b i) (c i) w / (1-w))
      (fun i => separator_re hw h (a i) (b i) (c i) (ha i) (hgap i))
    have he : (∑ i, (weight i : ℂ) * (shape (a i) (b i) (c i) w / (1-w))) = 0 := by
      calc
        _ = (∑ i, (weight i : ℂ) * shape (a i) (b i) (c i) w) * (1-w)⁻¹ := by
          simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
        _ = 0 := by rw [hz, zero_mul]
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp

end WastlundRankFourSeparator

open scoped BigOperators

namespace WastlundRankFourTable

def t00 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 88952678350848
  | 1 => 293438786877702144
  | 2 => (-170711432874196992)
  | 3 => (-33415499540201472)
  | 4 => (-1426099439665152)
  | 5 => 14144521315811328
  | 6 => 1857276272443392
  | _ => 0

def t01 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 15344077387198464
  | 1 => 923196078901297152
  | 2 => (-408835664452141056)
  | 3 => (-106934927393488896)
  | 4 => (-13798046970740736)
  | 5 => 28994164926971904
  | 6 => 4284779234328576
  | _ => 0

def t02 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 56046482306500608
  | 1 => 1147893463143128064
  | 2 => (-348193997985196032)
  | 3 => (-129098860761587712)
  | 4 => (-24258956221857792)
  | 5 => 19519379293913088
  | 6 => 3490188819136512
  | _ => 0

def t03 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 77676541155290880
  | 1 => 720242688208919040
  | 2 => (-126094086357995520)
  | 3 => (-74537386431160320)
  | 4 => (-15770556092805120)
  | 5 => 4998069019975680
  | 6 => 1225446133432320
  | _ => 0

def t04 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 50670244720271232
  | 1 => 238803783500484096
  | 2 => (-15150001511843328)
  | 3 => (-22106228333979648)
  | 4 => (-4336996325664768)
  | 5 => 303154176663552
  | 6 => 165649808252928
  | _ => 0

def t05 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 15604550031142656
  | 1 => 39096423072695808
  | 2 => 1106869041432576
  | 3 => (-3379623069302784)
  | 4 => (-466481508102144)
  | 5 => (-22221549379584)
  | 6 => 2800909615104
  | _ => 0

def t06 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 1819488868509312
  | 1 => 2399156661597696
  | 2 => 232550602532352
  | 3 => (-231348258183168)
  | 4 => (-13032584460288)
  | 5 => 2957611180032
  | 6 => (-88622456832)
  | _ => 0

def t10 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 15344077387198464
  | 1 => 923196078901297152
  | 2 => (-408835664452141056)
  | 3 => (-106934927393488896)
  | 4 => (-13798046970740736)
  | 5 => 28994164926971904
  | 6 => 4284779234328576
  | _ => 0

def t11 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 116083431682993152
  | 1 => 2879537520476553216
  | 2 => (-911052911587012608)
  | 3 => (-315171921331273728)
  | 4 => (-51537250344910848)
  | 5 => 59898475184259072
  | 6 => 9858985238396928
  | _ => 0

def t12 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 295125934752255744
  | 1 => 3539956559674304512
  | 2 => (-669920004755864576)
  | 3 => (-354840461039906816)
  | 4 => (-67076656936800256)
  | 5 => 41278726617104384
  | 6 => 8050561379188736
  | _ => 0

def t13 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 346556604337611840
  | 1 => 2189762337891448320
  | 2 => (-156926521862895360)
  | 3 => (-194604199007093760)
  | 4 => (-38536266763484160)
  | 5 => 11461956876042240
  | 6 => 2887788620328960
  | _ => 0

def t14 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 204202394719178976
  | 1 => 713882594917568768
  | 2 => 23698010178087296
  | 3 => (-55881269648203264)
  | 4 => (-10491098251149824)
  | 5 => 1097845429927936
  | 6 => 427152960784384
  | _ => 0

def t15 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 58487665618675008
  | 1 => 114596684869246464
  | 2 => 14338221419635968
  | 3 => (-8472961386304512)
  | 4 => (-1378394727508992)
  | 5 => 14922549362688
  | 6 => 15777159770112
  | _ => 0

def t16 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 6455294780646816
  | 1 => 6861309744077568
  | 2 => 1416446999646336
  | 3 => (-592423643073024)
  | 4 => (-86109677213184)
  | 5 => 4617635659776
  | 6 => 57444194304
  | _ => 0

def t20 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 56046482306500608
  | 1 => 1147893463143128064
  | 2 => (-348193997985196032)
  | 3 => (-129098860761587712)
  | 4 => (-24258956221857792)
  | 5 => 19519379293913088
  | 6 => 3490188819136512
  | _ => 0

def t21 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 295125934752255744
  | 1 => 3539956559674304512
  | 2 => (-669920004755864576)
  | 3 => (-354840461039906816)
  | 4 => (-67076656936800256)
  | 5 => 41278726617104384
  | 6 => 8050561379188736
  | _ => 0

def t22 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 607672158379267968
  | 1 => 4291237270206715584
  | 2 => (-312846462452499072)
  | 3 => (-372022495307377152)
  | 4 => (-70159705544543232)
  | 5 => 30172181868469248
  | 6 => 6670047834028032
  | _ => 0

def t23 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 621901198640778480
  | 1 => 2610365502201214240
  | 2 => 97232669789198080
  | 3 => (-190919385908702720)
  | 4 => (-35736977152587520)
  | 5 => 9809690320417280
  | 6 => 2514020364523520
  | _ => 0

def t24 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 332684217979254072
  | 1 => 834455670298529376
  | 2 => 117167599336305312
  | 3 => (-51546517452167808)
  | 4 => (-9895668558630528)
  | 5 => 1490823239035392
  | 6 => 431961038059008
  | _ => 0

def t25 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 88619539767073776
  | 1 => 130863179427329248
  | 2 => 31470185456058496
  | 3 => (-7413018398910464)
  | 4 => (-1652037963668224)
  | 5 => 93362965454336
  | 6 => 28092173471744
  | _ => 0

def t26 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 9243814495085352
  | 1 => 7598837654474976
  | 2 => 2655711590781792
  | 3 => (-504991826387328)
  | 4 => (-151341728024448)
  | 5 => (-604498441728)
  | 6 => 476225960448
  | _ => 0

def t30 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 77676541155290880
  | 1 => 720242688208919040
  | 2 => (-126094086357995520)
  | 3 => (-74537386431160320)
  | 4 => (-15770556092805120)
  | 5 => 4998069019975680
  | 6 => 1225446133432320
  | _ => 0

def t31 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 346556604337611840
  | 1 => 2189762337891448320
  | 2 => (-156926521862895360)
  | 3 => (-194604199007093760)
  | 4 => (-38536266763484160)
  | 5 => 11461956876042240
  | 6 => 2887788620328960
  | _ => 0

def t32 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 621901198640778480
  | 1 => 2610365502201214240
  | 2 => 97232669789198080
  | 3 => (-190919385908702720)
  | 4 => (-35736977152587520)
  | 5 => 9809690320417280
  | 6 => 2514020364523520
  | _ => 0

def t33 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 569748435529254300
  | 1 => 1557632513186760400
  | 2 => 226562959123142800
  | 3 => (-89675241881691200)
  | 4 => (-17163718672379200)
  | 5 => 4200218914092800
  | 6 => 1055891192979200
  | _ => 0

def t34 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 279283242879604170
  | 1 => 486950616349283360
  | 2 => 124240409761785320
  | 3 => (-21109698055758880)
  | 4 => (-5123425892682080)
  | 5 => 932012576869120
  | 6 => 225623151786880
  | _ => 0

def t35 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 69402119090026860
  | 1 => 74317605820999280
  | 2 => 27984095623980560
  | 3 => (-2406566329599040)
  | 4 => (-1039728776920640)
  | 5 => 73212052168960
  | 6 => 21919946755840
  | _ => 0

def t36 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 6846176281219470
  | 1 => 4153650139791360
  | 2 => 2241539691240120
  | 3 => (-119536822762080)
  | 4 => (-108755074709280)
  | 5 => (-4384074958080)
  | 6 => 510110321280
  | _ => 0

def t40 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 50670244720271232
  | 1 => 238803783500484096
  | 2 => (-15150001511843328)
  | 3 => (-22106228333979648)
  | 4 => (-4336996325664768)
  | 5 => 303154176663552
  | 6 => 165649808252928
  | _ => 0

def t41 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 204202394719178976
  | 1 => 713882594917568768
  | 2 => 23698010178087296
  | 3 => (-55881269648203264)
  | 4 => (-10491098251149824)
  | 5 => 1097845429927936
  | 6 => 427152960784384
  | _ => 0

def t42 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 332684217979254072
  | 1 => 834455670298529376
  | 2 => 117167599336305312
  | 3 => (-51546517452167808)
  | 4 => (-9895668558630528)
  | 5 => 1490823239035392
  | 6 => 431961038059008
  | _ => 0

def t43 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 279283242879604170
  | 1 => 486950616349283360
  | 2 => 124240409761785320
  | 3 => (-21109698055758880)
  | 4 => (-5123425892682080)
  | 5 => 932012576869120
  | 6 => 225623151786880
  | _ => 0

def t44 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 126973590992034363
  | 1 => 148298313582359064
  | 2 => 57009761014017948
  | 3 => (-3305383898496432)
  | 4 => (-1704521257570512)
  | 5 => 254831839258368
  | 6 => 62896295429952
  | _ => 0

def t45 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 29612524684470354
  | 1 => 21885694685823872
  | 2 => 12041712996989384
  | 3 => 82498437890144
  | 4 => (-357123776144096)
  | 5 => 16278587378944
  | 6 => 7945072356736
  | _ => 0

def t46 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 2770108591693833
  | 1 => 1161138571303464
  | 2 => 952774098382068
  | 3 => 49660418571888
  | 4 => (-34461778110192)
  | 5 => (-2672660781312)
  | 6 => 214043186112
  | _ => 0

def t50 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 15604550031142656
  | 1 => 39096423072695808
  | 2 => 1106869041432576
  | 3 => (-3379623069302784)
  | 4 => (-466481508102144)
  | 5 => (-22221549379584)
  | 6 => 2800909615104
  | _ => 0

def t51 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 58487665618675008
  | 1 => 114596684869246464
  | 2 => 14338221419635968
  | 3 => (-8472961386304512)
  | 4 => (-1378394727508992)
  | 5 => 14922549362688
  | 6 => 15777159770112
  | _ => 0

def t52 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 88619539767073776
  | 1 => 130863179427329248
  | 2 => 31470185456058496
  | 3 => (-7413018398910464)
  | 4 => (-1652037963668224)
  | 5 => 93362965454336
  | 6 => 28092173471744
  | _ => 0

def t53 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 69402119090026860
  | 1 => 74317605820999280
  | 2 => 27984095623980560
  | 3 => (-2406566329599040)
  | 4 => (-1039728776920640)
  | 5 => 73212052168960
  | 6 => 21919946755840
  | _ => 0

def t54 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 29612524684470354
  | 1 => 21885694685823872
  | 2 => 12041712996989384
  | 3 => 82498437890144
  | 4 => (-357123776144096)
  | 5 => 16278587378944
  | 6 => 7945072356736
  | _ => 0

def t55 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 6528321420051132
  | 1 => 3081199258434256
  | 2 => 2495844308403472
  | 3 => 198559003951552
  | 4 => (-61477171010368)
  | 5 => (-1308764731648)
  | 6 => 1176570722048
  | _ => 0

def t56 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 581491646066214
  | 1 => 150192762831072
  | 2 => 199393857539544
  | 3 => 29174318371104
  | 4 => (-3957427525536)
  | 5 => (-594166653696)
  | 6 => 35521804416
  | _ => 0

def t60 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 1819488868509312
  | 1 => 2399156661597696
  | 2 => 232550602532352
  | 3 => (-231348258183168)
  | 4 => (-13032584460288)
  | 5 => 2957611180032
  | 6 => (-88622456832)
  | _ => 0

def t61 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 6455294780646816
  | 1 => 6861309744077568
  | 2 => 1416446999646336
  | 3 => (-592423643073024)
  | 4 => (-86109677213184)
  | 5 => 4617635659776
  | 6 => 57444194304
  | _ => 0

def t62 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 9243814495085352
  | 1 => 7598837654474976
  | 2 => 2655711590781792
  | 3 => (-504991826387328)
  | 4 => (-151341728024448)
  | 5 => (-604498441728)
  | 6 => 476225960448
  | _ => 0

def t63 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 6846176281219470
  | 1 => 4153650139791360
  | 2 => 2241539691240120
  | 3 => (-119536822762080)
  | 4 => (-108755074709280)
  | 5 => (-4384074958080)
  | 6 => 510110321280
  | _ => 0

def t64 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 2770108591693833
  | 1 => 1161138571303464
  | 2 => 952774098382068
  | 3 => 49660418571888
  | 4 => (-34461778110192)
  | 5 => (-2672660781312)
  | 6 => 214043186112
  | _ => 0

def t65 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 581491646066214
  | 1 => 150192762831072
  | 2 => 199393857539544
  | 3 => 29174318371104
  | 4 => (-3957427525536)
  | 5 => (-594166653696)
  | 6 => 35521804416
  | _ => 0

def t66 (k : Fin 7) : ℤ :=
  match k.val with
  | 0 => 49550752644003
  | 1 => 6019759323864
  | 2 => 16344256729788
  | 3 => 3893518534608
  | 4 => 13911146928
  | 5 => (-41057908992)
  | 6 => 1429630272
  | _ => 0

def r0 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => t00 k
  | 1 => t01 k
  | 2 => t02 k
  | 3 => t03 k
  | 4 => t04 k
  | 5 => t05 k
  | 6 => t06 k
  | _ => 0

def r1 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => t10 k
  | 1 => t11 k
  | 2 => t12 k
  | 3 => t13 k
  | 4 => t14 k
  | 5 => t15 k
  | 6 => t16 k
  | _ => 0

def r2 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => t20 k
  | 1 => t21 k
  | 2 => t22 k
  | 3 => t23 k
  | 4 => t24 k
  | 5 => t25 k
  | 6 => t26 k
  | _ => 0

def r3 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => t30 k
  | 1 => t31 k
  | 2 => t32 k
  | 3 => t33 k
  | 4 => t34 k
  | 5 => t35 k
  | 6 => t36 k
  | _ => 0

def r4 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => t40 k
  | 1 => t41 k
  | 2 => t42 k
  | 3 => t43 k
  | 4 => t44 k
  | 5 => t45 k
  | 6 => t46 k
  | _ => 0

def r5 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => t50 k
  | 1 => t51 k
  | 2 => t52 k
  | 3 => t53 k
  | 4 => t54 k
  | 5 => t55 k
  | 6 => t56 k
  | _ => 0

def r6 (j k : Fin 7) : ℤ :=
  match j.val with
  | 0 => t60 k
  | 1 => t61 k
  | 2 => t62 k
  | 3 => t63 k
  | 4 => t64 k
  | 5 => t65 k
  | 6 => t66 k
  | _ => 0

def data (i j k : Fin 7) : ℤ :=
  match i.val with
  | 0 => r0 j k
  | 1 => r1 j k
  | 2 => r2 j k
  | 3 => r3 j k
  | 4 => r4 j k
  | 5 => r5 j k
  | 6 => r6 j k
  | _ => 0

abbrev Pairs := Fin 7 × Fin 7
def alphaZ (p : Pairs) : ℤ := data p.1 p.2 0
def betaZ (p : Pairs) : ℤ := data p.1 p.2 1
def tailZ (p : Pairs) (j : Fin 5) : ℤ := data p.1 p.2 ⟨j.val+2, by omega⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem table_checked : ∀ p : Pairs, 0 < alphaZ p ∧
    2 * (∑ j, |tailZ p j|) < alphaZ p + 2 * betaZ p := by decide

def component (p : Pairs) (w : ℂ) : ℂ :=
  WastlundRankFourSeparator.shape (alphaZ p : ℝ) (betaZ p : ℝ)
    (fun j => (tailZ p j : ℝ)) w

def combined (X Y w : ℂ) : ℂ :=
  ∑ p : Pairs, X^p.1.val * Y^p.2.val * component p w

theorem combined_ne_zero {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    combined (X : ℂ) (Y : ℂ) w ≠ 0 := by
  have ha (p : Pairs) : 0 < (alphaZ p : ℝ) := by exact_mod_cast (table_checked p).1
  have hg (p : Pairs) : (∑ j, |(tailZ p j : ℝ)|) < (alphaZ p : ℝ)/2+(betaZ p : ℝ) := by
    have h : (2 : ℝ)*(∑ j, |(tailZ p j : ℝ)|) < (alphaZ p : ℝ)+2*(betaZ p : ℝ) := by
      exact_mod_cast (table_checked p).2
    linarith
  have hpos : ∃ p : Pairs, 0 < X^p.1.val * Y^p.2.val := ⟨(0,0), by simp⟩
  simpa only [combined, component, Complex.ofReal_mul, Complex.ofReal_pow] using
    WastlundRankFourSeparator.weighted_ne_zero
      (fun p : Pairs => X^p.1.val * Y^p.2.val)
      (fun p => (alphaZ p : ℝ)) (fun p => (betaZ p : ℝ)) (fun p j => (tailZ p j : ℝ))
      (fun p => mul_nonneg (pow_nonneg hX _) (pow_nonneg hY _)) hpos ha hg w hw

end WastlundRankFourTable

open scoped BigOperators

namespace WastlundRankFourTableIdentity

open WastlundRankFourFormula WastlundRankFourTable

/-- Homogenize only the spectral variable. This permits a disk automorphism
without dividing by any polynomial in the spectral parameter. -/
def hom (m n t u : ℂ) : ℂ :=
  falling m n * (m*n*u-3*t)*(m*(n-1)*u-2*t)*(m*(n-2)*u-t)*
    ((m-1)*n*u-2*t)*((m-1)*(n-1)*u-t)*((m-2)*n*u-t) +
    g2 m n*t^2*u^4 + g3 m n*t^3*u^3 + g4 m n*t^4*u^2 + (22*falling m n)*t^5*u

theorem homogenize (m n z t u : ℂ) (ht : z*u = t) :
    hom m n t u = u^6 * rawNumerator m n z := by
  subst t
  unfold hom rawNumerator jansonRaw
  ring

/- The 49 certified shapes are precisely the coefficients at powers of the
real dimension offsets, after the rank-four disk automorphism. -/
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 32000 in
theorem evaluated (X Y w : ℂ) :
    hom (X+4) (Y+4) (43*((X+4)*(Y+4))*(1+2*w)) (160*(2+w)) =
       4*((X+4)*(Y+4))^4 * combined X Y w := by
  unfold hom falling g2 g3 g4
  norm_num [combined, Fintype.sum_prod_type, Fin.sum_univ_succ, component,
    WastlundRankFourSeparator.shape, alphaZ, betaZ, tailZ, data,
    r0, r1, r2, r3, r4, r5, r6, t00, t01, t02, t03, t04, t05, t06, t10, t11, t12, t13, t14, t15, t16, t20, t21, t22, t23, t24, t25, t26, t30, t31, t32, t33, t34, t35, t36, t40, t41, t42, t43, t44, t45, t46, t50, t51, t52, t53, t54, t55, t56, t60, t61, t62, t63, t64, t65, t66]
  <;> ring

end WastlundRankFourTableIdentity

namespace WastlundRankFourDisk

open WastlundRankFourFormula WastlundRankFourRecurrence
open WastlundRankFourTable WastlundRankFourTableIdentity

/-- The rank-four numerator is zero-free on the enlarged closed disk for all
real dimensions in the quadrant. The denominator has poles which this does
not purport to remove. -/
theorem enlarged {m n : ℝ} (hm : 4 ≤ m) (hn : 4 ≤ n) (z : ℂ)
    (hz : ‖z‖ ≤ (43 / 160 : ℝ)*m*n) : rawNumerator (m:ℂ) (n:ℂ) z ≠ 0 := by
  have hmp : 0 < m := by linarith
  have hnp : 0 < n := by linarith
  let w := WastlundRankFourMobius.diskMap (WastlundRankFourMobius.normalized m n z)
  have hd := WastlundRankFourMobius.physical_disk hmp hnp hz
  have hw : ‖w‖ ≤ 1 := hd.2.1
  have hparam : 160*z*(2+w) = 43*(m:ℂ)*(n:ℂ)*(1+2*w) := hd.2.2.2.2
  have ht : z*(160*(2+w)) = 43*((m:ℂ)*(n:ℂ))*(1+2*w) := by
    linear_combination hparam
  have mx : ((m-4 : ℝ) : ℂ) + 4 = (m : ℂ) := by push_cast; ring
  have ny : ((n-4 : ℝ) : ℂ) + 4 = (n : ℂ) := by push_cast; ring
  have he := evaluated ((m-4:ℝ):ℂ) ((n-4:ℝ):ℂ) w
  rw [mx,ny] at he
  have he' := homogenize (m:ℂ) (n:ℂ) z _ _ ht
  have hc := combined_ne_zero (sub_nonneg.mpr hm) (sub_nonneg.mpr hn) w hw
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hmp.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  intro hzero
  rw [hzero, mul_zero] at he'
  rw [he'] at he
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero hm0 hn0))) hc he.symm

theorem denominator_zero_arg {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    denominator m n 0 ≠ 0 := by
  have m0 : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have mi (i : ℕ) (hi : i < 4) : (m:ℂ) - (i:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show m ≠ i by omega))
  have ni (i : ℕ) (hi : i < 4) : (n:ℂ) - (i:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show n ≠ i by omega))
  have hm1 : (m:ℂ)-1 ≠ 0 := by simpa using mi 1 (by decide)
  have hm2 : (m:ℂ)-2 ≠ 0 := by simpa using mi 2 (by decide)
  have hm3 : (m:ℂ)-3 ≠ 0 := by simpa using mi 3 (by decide)
  have hn1 : (n:ℂ)-1 ≠ 0 := by simpa using ni 1 (by decide)
  have hn2 : (n:ℂ)-2 ≠ 0 := by simpa using ni 2 (by decide)
  have hn3 : (n:ℂ)-3 ≠ 0 := by simpa using ni 3 (by decide)
  simp [denominator, m0, n0, hm1, hm2, hm3, hn1, hn2, hn3]

/-- Discharges the entire H2 proposition of the upstream R1 reduction. -/
theorem r1_H2 : WastlundRankFourTransfer.recurrenceNonzero := by
  apply WastlundRankFourTransfer.transfer
  intro m n hm hn z hz
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hb : ‖z‖ ≤ (43/160:ℝ)*m*n := hz.trans (by
    have hmn : 0 ≤ (m:ℝ)*n := by positivity
    nlinarith)
  exact div_ne_zero (enlarged hm' hn' z hb) (denominator_zero_arg hm hn)

end WastlundRankFourDisk

namespace OMA
theorem solution :
∀ m n : ℕ, 4 ≤ m → 4 ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / 4 →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - 4 + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          ((n - 4 + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L 4 4 ≠ 0
  := WastlundRankFourDisk.r1_H2
end OMA
