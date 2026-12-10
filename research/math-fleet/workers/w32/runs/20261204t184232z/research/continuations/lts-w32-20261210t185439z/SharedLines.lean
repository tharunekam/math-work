import Mathlib

namespace Fleet661

/-- Actual distance identity in the shared-bisector scalar coordinates. -/
theorem sharedLines_norm_identity (T x y : ℤ) :
    ((1+T^2)*x-(T^2-1)*y)^2+(2*T*y)^2 =
      (1+T^2)*((1+T^2)*(x-y)^2+4*x*y) := by
  ring

/-- Reflected endpoints give the same actual squared label along the bisector. -/
theorem sharedLines_reflected_pair (a b x y : ℝ) :
    (a-x)^2+(b-(b+y))^2 = (a-x)^2+(b-(b-y))^2 := by
  ring

/-- A small product difference cannot cancel a nonzero integral gap term. -/
theorem sharedLines_product_decode (q a b c d : ℤ) (hq : 0 < q)
    (hl : -q < 4*(a*b-c*d)) (hu : 4*(a*b-c*d) < q)
    (h : q*(a-b)^2+4*a*b=q*(c-d)^2+4*c*d) : a*b=c*d := by
  have he : q*((a-b)^2-(c-d)^2) = -4*(a*b-c*d) := by
    linear_combination h
  by_contra hn
  have hne : (a-b)^2-(c-d)^2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    apply hn
    linarith only [he]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hh : (a-b)^2-(c-d)^2 ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hq)
    linarith only [he,hm,hu]
  · have hh : 1 ≤ (a-b)^2-(c-d)^2 := by omega
    have hm := mul_le_mul_of_nonneg_left hh (le_of_lt hq)
    linarith only [he,hm,hl]

/-- Equal products and squared gaps determine an unordered pair up to joint sign. -/
theorem sharedLines_pair_decode (a b c d : ℤ) (hp : a*b=c*d)
    (hg : (a-b)^2=(c-d)^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨
      (a= -d ∧ b= -c) ∨ (a= -c ∧ b= -d) := by
  have hs : (a+b)^2=(c+d)^2 := by nlinarith only [hp,hg]
  have h1 : (a+b-(c+d))*(a+b+(c+d))=0 := by nlinarith only [hs]
  have h2 : (a-b-(c-d))*(a-b+(c-d))=0 := by nlinarith only [hg]
  rcases mul_eq_zero.mp h1 with h1 | h1 <;> rcases mul_eq_zero.mp h2 with h2 | h2
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩

/-- Integer dot-product gap excludes another line group in the separated range. -/
theorem sharedLines_group_exclusion (q Q L R I : ℤ)
    (hq : 0 < q) (hR : R ≤ Q-1) (hLI : L*I < q) :
    q*R+L*I < q*Q := by
  have h := mul_le_mul_of_nonneg_left hR (le_of_lt hq)
  linarith only [h,hLI]

end Fleet661
