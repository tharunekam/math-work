import RankFiveBoxRecurrence

noncomputable section

namespace WastlundRankFiveBoxRecurrence

/-- The fifteen off-diagonal factors of the five-stage recurrence. -/
def denominator (m n z : ℂ) : ℂ :=
  let h1 := n-4
  let h2 := n-3
  let h3 := n-2
  let h4 := n-1
  let h5 := n-0
  ((m-0)*h1-1*z) * ((m-0)*h2-2*z) * ((m-1)*h2-1*z) * ((m-0)*h3-3*z) * ((m-1)*h3-2*z) * ((m-2)*h3-1*z) * ((m-0)*h4-4*z) * ((m-1)*h4-3*z) * ((m-2)*h4-2*z) * ((m-3)*h4-1*z) * ((m-0)*h5-5*z) * ((m-1)*h5-4*z) * ((m-2)*h5-3*z) * ((m-3)*h5-2*z) * ((m-4)*h5-1*z)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000 in
/-- Clearing every literal R1 equation, including the last diagonal, holds at
arbitrary complex spectral parameters and also when a pivot vanishes. -/
theorem forwardNumerator_eq (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) (z : ℂ)
    (L : ℕ → ℕ → ℂ) (hzero : L 0 0 = 1)
    (hoff : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - 5 + i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) * L i j =
        ((n-5+i : ℕ) : ℂ) * L (i-1) j +
          if j = 0 then 0 else ((i-j+1 : ℕ) : ℂ) * ((m-j : ℕ) : ℂ) * z * L i (j-1) +
            ((m-j : ℕ) : ℂ) * ((n-5+i : ℕ) : ℂ) * L (i-1) (j-1))
    (hdiag : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ((n-5+i : ℕ) : ℂ) * L i i =
      z * L i (i-1) + ((n-5+i : ℕ) : ℂ) * L (i-1) (i-1)) :
    (horizon n * denominator m n z) * L 5 5 = forwardNumerator m n z := by
  let h1 := (n : ℂ) - 4
  let h2 := (n : ℂ) - 3
  let h3 := (n : ℂ) - 2
  let h4 := (n : ℂ) - 1
  let h5 := (n : ℂ) - 0
  let d10 := ((m : ℂ)-0)*h1-1*z
  let d11 := h1
  let d20 := ((m : ℂ)-0)*h2-2*z
  let d21 := ((m : ℂ)-1)*h2-1*z
  let d22 := h2
  let d30 := ((m : ℂ)-0)*h3-3*z
  let d31 := ((m : ℂ)-1)*h3-2*z
  let d32 := ((m : ℂ)-2)*h3-1*z
  let d33 := h3
  let d40 := ((m : ℂ)-0)*h4-4*z
  let d41 := ((m : ℂ)-1)*h4-3*z
  let d42 := ((m : ℂ)-2)*h4-2*z
  let d43 := ((m : ℂ)-3)*h4-1*z
  let d44 := h4
  let d50 := ((m : ℂ)-0)*h5-5*z
  let d51 := ((m : ℂ)-1)*h5-4*z
  let d52 := ((m : ℂ)-2)*h5-3*z
  let d53 := ((m : ℂ)-3)*h5-2*z
  let d54 := ((m : ℂ)-4)*h5-1*z
  let d55 := h5
  let n00 : ℂ := 1
  let n10 := h1*(1)*n00
  let n11 := z*(1)*n10 + h1*(d10)*n00
  let n20 := h2*(d11)*n10
  let n21 := h2*(d20)*n11 + (2*((m : ℂ)-1)*z)*(1)*n20 + (((m : ℂ)-1)*h2)*(d11 * d20)*n10
  let n22 := z*(1)*n21 + h2*(d20 * d21)*n11
  let n30 := h3*(d21 * d22)*n20
  let n31 := h3*(d22 * d30)*n21 + (3*((m : ℂ)-1)*z)*(1)*n30 + (((m : ℂ)-1)*h3)*(d21 * d22 * d30)*n20
  let n32 := h3*(d30 * d31)*n22 + (2*((m : ℂ)-2)*z)*(1)*n31 + (((m : ℂ)-2)*h3)*(d22 * d30 * d31)*n21
  let n33 := z*(1)*n32 + h3*(d30 * d31 * d32)*n22
  let n40 := h4*(d31 * d32 * d33)*n30
  let n41 := h4*(d32 * d33 * d40)*n31 + (4*((m : ℂ)-1)*z)*(1)*n40 + (((m : ℂ)-1)*h4)*(d31 * d32 * d33 * d40)*n30
  let n42 := h4*(d33 * d40 * d41)*n32 + (3*((m : ℂ)-2)*z)*(1)*n41 + (((m : ℂ)-2)*h4)*(d32 * d33 * d40 * d41)*n31
  let n43 := h4*(d40 * d41 * d42)*n33 + (2*((m : ℂ)-3)*z)*(1)*n42 + (((m : ℂ)-3)*h4)*(d33 * d40 * d41 * d42)*n32
  let n44 := z*(1)*n43 + h4*(d40 * d41 * d42 * d43)*n33
  let n50 := h5*(d41 * d42 * d43 * d44)*n40
  let n51 := h5*(d42 * d43 * d44 * d50)*n41 + (5*((m : ℂ)-1)*z)*(1)*n50 + (((m : ℂ)-1)*h5)*(d41 * d42 * d43 * d44 * d50)*n40
  let n52 := h5*(d43 * d44 * d50 * d51)*n42 + (4*((m : ℂ)-2)*z)*(1)*n51 + (((m : ℂ)-2)*h5)*(d42 * d43 * d44 * d50 * d51)*n41
  let n53 := h5*(d44 * d50 * d51 * d52)*n43 + (3*((m : ℂ)-3)*z)*(1)*n52 + (((m : ℂ)-3)*h5)*(d43 * d44 * d50 * d51 * d52)*n42
  let n54 := h5*(d50 * d51 * d52 * d53)*n44 + (2*((m : ℂ)-4)*z)*(1)*n53 + (((m : ℂ)-4)*h5)*(d44 * d50 * d51 * d52 * d53)*n43
  let n55 := z*(1)*n54 + h5*(d50 * d51 * d52 * d53 * d54)*n44
  have cm1 : ((m-1 : ℕ) : ℂ) = (m:ℂ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega)] <;> norm_num
  have cm2 : ((m-2 : ℕ) : ℂ) = (m:ℂ)-2 := by
    rw [Nat.cast_sub (show 2 ≤ m by omega)] <;> norm_num
  have cm3 : ((m-3 : ℕ) : ℂ) = (m:ℂ)-3 := by
    rw [Nat.cast_sub (show 3 ≤ m by omega)] <;> norm_num
  have cm4 : ((m-4 : ℕ) : ℂ) = (m:ℂ)-4 := by
    rw [Nat.cast_sub (show 4 ≤ m by omega)] <;> norm_num
  have cn1 : ((n-5+1 : ℕ) : ℂ) = h1 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h1] <;> ring
  have cn2 : ((n-5+2 : ℕ) : ℂ) = h2 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h2] <;> ring
  have cn3 : ((n-5+3 : ℕ) : ℂ) = h3 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h3] <;> ring
  have cn4 : ((n-5+4 : ℕ) : ℂ) = h4 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h4] <;> ring
  have cn5 : ((n-5+5 : ℕ) : ℂ) = h5 := by
    rw [Nat.cast_add, Nat.cast_sub hn] <;> norm_num [h5] <;> ring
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
  have r21 : d21 * L 2 1 = h2 * L 1 1 + (2*((m:ℂ)-1)*z) * L 2 0 + (((m:ℂ)-1)*h2) * L 1 0 := by
    have raw := hoff 2 (by decide) (by decide) 1 (by decide)
    rw [cn2, cm1] at raw
    norm_num [d21] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e21 : p21 * L 2 1 = n21 := by
    calc
      _ = p20 * (d21 * L 2 1) := mul_assoc _ _ _
      _ = h2 * (d20) * (p11 * L 1 1) + (2*((m:ℂ)-1)*z) * (1) * (p20 * L 2 0) + (((m:ℂ)-1)*h2) * (d11 * d20) * (p10 * L 1 0) := by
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
  have r31 : d31 * L 3 1 = h3 * L 2 1 + (3*((m:ℂ)-1)*z) * L 3 0 + (((m:ℂ)-1)*h3) * L 2 0 := by
    have raw := hoff 3 (by decide) (by decide) 1 (by decide)
    rw [cn3, cm1] at raw
    norm_num [d31] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e31 : p31 * L 3 1 = n31 := by
    calc
      _ = p30 * (d31 * L 3 1) := mul_assoc _ _ _
      _ = h3 * (d22 * d30) * (p21 * L 2 1) + (3*((m:ℂ)-1)*z) * (1) * (p30 * L 3 0) + (((m:ℂ)-1)*h3) * (d21 * d22 * d30) * (p20 * L 2 0) := by
        rw [r31]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e21, e30, e20] <;> rfl
  let p32 : ℂ := p31 * d32
  have r32 : d32 * L 3 2 = h3 * L 2 2 + (2*((m:ℂ)-2)*z) * L 3 1 + (((m:ℂ)-2)*h3) * L 2 1 := by
    have raw := hoff 3 (by decide) (by decide) 2 (by decide)
    rw [cn3, cm2] at raw
    norm_num [d32] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e32 : p32 * L 3 2 = n32 := by
    calc
      _ = p31 * (d32 * L 3 2) := mul_assoc _ _ _
      _ = h3 * (d30 * d31) * (p22 * L 2 2) + (2*((m:ℂ)-2)*z) * (1) * (p31 * L 3 1) + (((m:ℂ)-2)*h3) * (d22 * d30 * d31) * (p21 * L 2 1) := by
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
  have r41 : d41 * L 4 1 = h4 * L 3 1 + (4*((m:ℂ)-1)*z) * L 4 0 + (((m:ℂ)-1)*h4) * L 3 0 := by
    have raw := hoff 4 (by decide) (by decide) 1 (by decide)
    rw [cn4, cm1] at raw
    norm_num [d41] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e41 : p41 * L 4 1 = n41 := by
    calc
      _ = p40 * (d41 * L 4 1) := mul_assoc _ _ _
      _ = h4 * (d32 * d33 * d40) * (p31 * L 3 1) + (4*((m:ℂ)-1)*z) * (1) * (p40 * L 4 0) + (((m:ℂ)-1)*h4) * (d31 * d32 * d33 * d40) * (p30 * L 3 0) := by
        rw [r41]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e31, e40, e30] <;> rfl
  let p42 : ℂ := p41 * d42
  have r42 : d42 * L 4 2 = h4 * L 3 2 + (3*((m:ℂ)-2)*z) * L 4 1 + (((m:ℂ)-2)*h4) * L 3 1 := by
    have raw := hoff 4 (by decide) (by decide) 2 (by decide)
    rw [cn4, cm2] at raw
    norm_num [d42] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e42 : p42 * L 4 2 = n42 := by
    calc
      _ = p41 * (d42 * L 4 2) := mul_assoc _ _ _
      _ = h4 * (d33 * d40 * d41) * (p32 * L 3 2) + (3*((m:ℂ)-2)*z) * (1) * (p41 * L 4 1) + (((m:ℂ)-2)*h4) * (d32 * d33 * d40 * d41) * (p31 * L 3 1) := by
        rw [r42]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e32, e41, e31] <;> rfl
  let p43 : ℂ := p42 * d43
  have r43 : d43 * L 4 3 = h4 * L 3 3 + (2*((m:ℂ)-3)*z) * L 4 2 + (((m:ℂ)-3)*h4) * L 3 2 := by
    have raw := hoff 4 (by decide) (by decide) 3 (by decide)
    rw [cn4, cm3] at raw
    norm_num [d43] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e43 : p43 * L 4 3 = n43 := by
    calc
      _ = p42 * (d43 * L 4 3) := mul_assoc _ _ _
      _ = h4 * (d40 * d41 * d42) * (p33 * L 3 3) + (2*((m:ℂ)-3)*z) * (1) * (p42 * L 4 2) + (((m:ℂ)-3)*h4) * (d33 * d40 * d41 * d42) * (p32 * L 3 2) := by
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
  let p50 : ℂ := p44 * d50
  have r50 : d50 * L 5 0 = h5 * L 4 0 := by
    have raw := hoff 5 (by decide) (by decide) 0 (by decide)
    rw [cn5] at raw
    norm_num [d50] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e50 : p50 * L 5 0 = n50 := by
    calc
      _ = p44 * (d50 * L 5 0) := mul_assoc _ _ _
      _ = h5 * (d41 * d42 * d43 * d44) * (p40 * L 4 0) := by
        rw [r50]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, p44, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e40] <;> rfl
  let p51 : ℂ := p50 * d51
  have r51 : d51 * L 5 1 = h5 * L 4 1 + (5*((m:ℂ)-1)*z) * L 5 0 + (((m:ℂ)-1)*h5) * L 4 0 := by
    have raw := hoff 5 (by decide) (by decide) 1 (by decide)
    rw [cn5, cm1] at raw
    norm_num [d51] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e51 : p51 * L 5 1 = n51 := by
    calc
      _ = p50 * (d51 * L 5 1) := mul_assoc _ _ _
      _ = h5 * (d42 * d43 * d44 * d50) * (p41 * L 4 1) + (5*((m:ℂ)-1)*z) * (1) * (p50 * L 5 0) + (((m:ℂ)-1)*h5) * (d41 * d42 * d43 * d44 * d50) * (p40 * L 4 0) := by
        rw [r51]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, p44, p50, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e41, e50, e40] <;> rfl
  let p52 : ℂ := p51 * d52
  have r52 : d52 * L 5 2 = h5 * L 4 2 + (4*((m:ℂ)-2)*z) * L 5 1 + (((m:ℂ)-2)*h5) * L 4 1 := by
    have raw := hoff 5 (by decide) (by decide) 2 (by decide)
    rw [cn5, cm2] at raw
    norm_num [d52] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e52 : p52 * L 5 2 = n52 := by
    calc
      _ = p51 * (d52 * L 5 2) := mul_assoc _ _ _
      _ = h5 * (d43 * d44 * d50 * d51) * (p42 * L 4 2) + (4*((m:ℂ)-2)*z) * (1) * (p51 * L 5 1) + (((m:ℂ)-2)*h5) * (d42 * d43 * d44 * d50 * d51) * (p41 * L 4 1) := by
        rw [r52]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, p44, p50, p51, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e42, e51, e41] <;> rfl
  let p53 : ℂ := p52 * d53
  have r53 : d53 * L 5 3 = h5 * L 4 3 + (3*((m:ℂ)-3)*z) * L 5 2 + (((m:ℂ)-3)*h5) * L 4 2 := by
    have raw := hoff 5 (by decide) (by decide) 3 (by decide)
    rw [cn5, cm3] at raw
    norm_num [d53] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e53 : p53 * L 5 3 = n53 := by
    calc
      _ = p52 * (d53 * L 5 3) := mul_assoc _ _ _
      _ = h5 * (d44 * d50 * d51 * d52) * (p43 * L 4 3) + (3*((m:ℂ)-3)*z) * (1) * (p52 * L 5 2) + (((m:ℂ)-3)*h5) * (d43 * d44 * d50 * d51 * d52) * (p42 * L 4 2) := by
        rw [r53]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, p44, p50, p51, p52, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e43, e52, e42] <;> rfl
  let p54 : ℂ := p53 * d54
  have r54 : d54 * L 5 4 = h5 * L 4 4 + (2*((m:ℂ)-4)*z) * L 5 3 + (((m:ℂ)-4)*h5) * L 4 3 := by
    have raw := hoff 5 (by decide) (by decide) 4 (by decide)
    rw [cn5, cm4] at raw
    norm_num [d54] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e54 : p54 * L 5 4 = n54 := by
    calc
      _ = p53 * (d54 * L 5 4) := mul_assoc _ _ _
      _ = h5 * (d50 * d51 * d52 * d53) * (p44 * L 4 4) + (2*((m:ℂ)-4)*z) * (1) * (p53 * L 5 3) + (((m:ℂ)-4)*h5) * (d44 * d50 * d51 * d52 * d53) * (p43 * L 4 3) := by
        rw [r54]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, p44, p50, p51, p52, p53, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e44, e53, e43] <;> rfl
  let p55 : ℂ := p54 * d55
  have r55 : d55 * L 5 5 = z * L 5 4 + h5 * L 4 4 := by
    have raw := hdiag 5 (by decide) (by decide)
    rw [cn5] at raw
    norm_num [d55] at raw ⊢ <;> first | exact raw | linear_combination raw
  have e55 : p55 * L 5 5 = n55 := by
    calc
      _ = p54 * (d55 * L 5 5) := mul_assoc _ _ _
      _ = z * (1) * (p54 * L 5 4) + h5 * (d50 * d51 * d52 * d53 * d54) * (p44 * L 4 4) := by
        rw [r55]
        simp only [mul_add, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, p44, p50, p51, p52, p53, p54, one_mul, mul_one] <;> ac_rfl
      _ = _ := by rw [e54, e44] <;> rfl
  have hp : horizon n * denominator m n z = p55 := by
    dsimp only [horizon, denominator, p00, p10, p11, p20, p21, p22, p30, p31, p32, p33, p40, p41, p42, p43, p44, p50, p51, p52, p53, p54, p55, d10, d11, d20, d21, d22, d30, d31, d32, d33, d40, d41, d42, d43, d44, d50, d51, d52, d53, d54, d55, h1, h2, h3, h4, h5]
    simp only [one_mul, sub_zero] <;> ac_rfl
  rw [hp]
  dsimp only [forwardNumerator, n55, n54, n53, n52, n51, n50, n44, n43, n42, n41, n40, n33, n32, n31, n30, n22, n21, n20, n11, n10, n00, d55, d54, d53, d52, d51, d50, d44, d43, d42, d41, d40, d33, d32, d31, d30, d22, d21, d20, d11, d10, h5, h4, h3, h2, h1] at e55 ⊢
  exact e55

/-- A nonzero cleared numerator excludes a zero endpoint for every R1 array. -/
theorem r1_nonzero_of_forward (m n : ℕ) (hm : 5 ≤ m) (hn : 5 ≤ n) (z : ℂ)
    (hF : forwardNumerator m n z ≠ 0)
    (L : ℕ → ℕ → ℂ) (hzero : L 0 0 = 1)
    (hoff : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - 5 + i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) * L i j =
        ((n-5+i : ℕ) : ℂ) * L (i-1) j +
          if j = 0 then 0 else ((i-j+1 : ℕ) : ℂ) * ((m-j : ℕ) : ℂ) * z * L i (j-1) +
            ((m-j : ℕ) : ℂ) * ((n-5+i : ℕ) : ℂ) * L (i-1) (j-1))
    (hdiag : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → ((n-5+i : ℕ) : ℂ) * L i i =
      z * L i (i-1) + ((n-5+i : ℕ) : ℂ) * L (i-1) (i-1)) : L 5 5 ≠ 0 := by
  intro hz
  have eqn := forwardNumerator_eq m n hm hn z L hzero hoff hdiag
  rw [hz, mul_zero] at eqn
  exact hF eqn.symm

end WastlundRankFiveBoxRecurrence
