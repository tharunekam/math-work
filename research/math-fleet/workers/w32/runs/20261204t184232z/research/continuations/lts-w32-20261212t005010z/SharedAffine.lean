
namespace Fleet661

/-- Partial fractions behind the exact shared-affine residue criterion. -/
theorem sharedAffine_partial_fraction (z a b : ℚ)
    (ha : z+a ≠ 0) (hb : z+b ≠ 0) (hab : b-a ≠ 0) :
    1/((z+a)*(z+b)) = (1/(z+a)-1/(z+b))/(b-a) := by
  field_simp [ha, hb, hab] <;> ring

/-- A strict modulus bound excludes a nonzero integer congruence. -/
theorem sharedAffine_small_multiple (p x k : ℤ) (hp : 0 < p)
    (hx : -p < x ∧ x < p) (h : x=p*k) : x=0 := by
  by_cases hk : k=0
  · simp [hk] at h
    exact h
  · have hs : k≤ -1 ∨ 1≤k := by omega
    rcases hs with hn | hn
    · nlinarith [mul_nonneg (show 0≤p by omega) (show 0≤ -1-k by omega)]
    · nlinarith [mul_nonneg (show 0≤p by omega) (show 0≤ k-1 by omega)]

/-- Fourth-root factorization for a polynomial phase quotient. -/
theorem sharedAffine_phase_factor (P H : ℂ) :
    P^4-H^4=(P-H)*(P+H)*(P^2+H^2) := by ring

/-- Actual polynomial norm identity for offsets 0, 1, 2, 3, 4. -/
theorem sharedAffine_resonance_1 (q t : ℤ) :
    let w0 := (q+1*t)*(q+2*t)*(q+3*t)*(q+4*t)
    let w1 := q*(q+2*t)*(q+3*t)*(q+4*t)
    let w2 := q*(q+1*t)*(q+3*t)*(q+4*t)
    let w3 := q*(q+1*t)*(q+2*t)*(q+4*t)
    let w4 := q*(q+1*t)*(q+2*t)*(q+3*t)
    (w0+(-w2)+w4)^2+(w1+(-w3))^2=(w0+(-w4))^2+(w1+(-w2)+w3)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 6. -/
theorem sharedAffine_resonance_2 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+6*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+6*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+6*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+6*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)
    (w0+(-w2)+w4)^2+(w1+(-w3))^2=(w0+(-w4))^2+(w1+(-w2)+w3)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 6. -/
theorem sharedAffine_resonance_3 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+6*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+6*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+6*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+6*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)
    (w0+(-w2))^2+(w1+(-w3)+w4)^2=(w0+(-w1)+w2+(-w4))^2+(w3)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 6. -/
theorem sharedAffine_resonance_4 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+6*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+6*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+6*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+6*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)
    (w0+(-w2)+w3+(-w4))^2+(w1)^2=(w0+(-w1)+w3)^2+(w2+(-w4))^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 1, 3, 4, 6, 7. -/
theorem sharedAffine_resonance_5 (q t : ℤ) :
    let w0 := (q+1*t)*(q+3*t)*(q+4*t)*(q+6*t)*(q+7*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+6*t)*(q+7*t)
    let w2 := q*(q+1*t)*(q+4*t)*(q+6*t)*(q+7*t)
    let w3 := q*(q+1*t)*(q+3*t)*(q+6*t)*(q+7*t)
    let w4 := q*(q+1*t)*(q+3*t)*(q+4*t)*(q+7*t)
    let w5 := q*(q+1*t)*(q+3*t)*(q+4*t)*(q+6*t)
    (w0+(-w2)+(-w3)+w5)^2+(w1+w4)^2=(w0+(-w1)+w2+w3+(-w4)+w5)^2+(0)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 5, 8. -/
theorem sharedAffine_resonance_6 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)*(q+8*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+5*t)*(q+8*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+5*t)*(q+8*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+5*t)*(q+8*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+8*t)
    let w5 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)
    (w0+w3+(-w4)+w5)^2+(w1+(-w2))^2=(w0+w1+(-w4)+(-w5))^2+(w2+w3)^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 5, 6, 8. -/
theorem sharedAffine_resonance_7 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w1 := q*(q+3*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w2 := q*(q+2*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+6*t)*(q+8*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+5*t)*(q+8*t)
    let w5 := q*(q+2*t)*(q+3*t)*(q+5*t)*(q+6*t)
    (w0+(-w2))^2+(w1+(-w3)+w4+(-w5))^2=(w0+(-w1)+w2+(-w4))^2+(w3+(-w5))^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 3, 4, 5, 6, 9. -/
theorem sharedAffine_resonance_8 (q t : ℤ) :
    let w0 := (q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)*(q+9*t)
    let w1 := q*(q+4*t)*(q+5*t)*(q+6*t)*(q+9*t)
    let w2 := q*(q+3*t)*(q+5*t)*(q+6*t)*(q+9*t)
    let w3 := q*(q+3*t)*(q+4*t)*(q+6*t)*(q+9*t)
    let w4 := q*(q+3*t)*(q+4*t)*(q+5*t)*(q+9*t)
    let w5 := q*(q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)
    (w0+(-w2))^2+(w1+(-w3)+w4+(-w5))^2=(w0+(-w1)+w2+(-w4))^2+(w3+(-w5))^2 := by
  dsimp
  ring

/-- Actual polynomial norm identity for offsets 0, 2, 3, 4, 5, 6, 8. -/
theorem sharedAffine_resonance_9 (q t : ℤ) :
    let w0 := (q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w1 := q*(q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w2 := q*(q+2*t)*(q+4*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w3 := q*(q+2*t)*(q+3*t)*(q+5*t)*(q+6*t)*(q+8*t)
    let w4 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+6*t)*(q+8*t)
    let w5 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)*(q+8*t)
    let w6 := q*(q+2*t)*(q+3*t)*(q+4*t)*(q+5*t)*(q+6*t)
    (w0+(-w1)+w2+(-w3)+w4+(-w5)+w6)^2+(0)^2=(w0+(-w2)+w4+(-w6))^2+(w1+(-w3)+w5)^2 := by
  dsimp
  ring

end Fleet661
