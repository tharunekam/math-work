import Mathlib

namespace Fleet661

theorem translated_diagonal_split_factor {R : Type*} [CommRing R]
    (r u x y : R) (hr : r^2 = -1) :
    (u+r*(x+y))*(u+r*(x-y)) = (u+r*x)^2+y^2 := by
  linear_combination -(y^2) * hr

theorem translated_diagonal_central (x y R : ℤ)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hxl : -R ≤ x) (hxu : x ≤ R)
    (hyl : -R ≤ y) (hyu : y ≤ R) :
    (- (R-1) ≤ x+y ∧ x+y ≤ R-1) ∨
      (- (R-1) ≤ x-y ∧ x-y ≤ R-1) := by
  by_cases hxp : 0 < x
  · by_cases hyp : 0 < y
    · right; omega
    · left; omega
  · by_cases hyp : 0 < y
    · left; omega
    · right; omega

theorem translated_patch_horizontal_gap (M U x y : ℤ) :
    (M*x+U)^2-(M*y+U)^2 = M*(x-y)*(M*(x+y)+2*U) := by
  ring

theorem translated_patch_horizontal_dvd (M U x y : ℤ) :
    M ∣ (M*x+U)^2-(M*y+U)^2 := by
  refine ⟨(x-y)*(M*(x+y)+2*U), ?_⟩
  ring

def translatedDiagonalSixA : Finset (ℤ × ℤ) :=
  {(-7353225420,-1),(-7353225420,1),(-7353225420,3),
   (-7351865344,-1),(-7351865344,1),(-7351865344,3)}
def translatedDiagonalSixB : Finset (ℤ × ℤ) :=
  {(0,0),(0,2),(1360076,0),(1360076,2),(2720152,0),(2720152,2)}
def translatedDiagonalSixSq (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  (p.1.1-p.2.1)^2+(p.1.2-p.2.2)^2

def translatedDiagonalSixPalette : Finset ℤ :=
  {54049924036308238337,54049924036308238345,
   54069924077334176401,54069924077334176409,
   54089927817973566017,54089927817973566025,
   54109935258226407185,54109935258226407193}

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem translatedDiagonalSix_certificate :
    translatedDiagonalSixA.card = 6 ∧ translatedDiagonalSixB.card = 6 ∧
    Disjoint translatedDiagonalSixA translatedDiagonalSixB ∧
    (translatedDiagonalSixA.product translatedDiagonalSixB).image
      translatedDiagonalSixSq = translatedDiagonalSixPalette ∧
    translatedDiagonalSixPalette.card = 8 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem translatedDiagonalSix_divisors :
    translatedDiagonalSixPalette.filter
      (fun d => (13 ∣ d ∨ 17 ∣ d ∨ 29 ∣ d) ∧
        (233 ∣ d ∨ 241 ∣ d ∨ 257 ∣ d)) =
      translatedDiagonalSixPalette ∧
    Nat.gcd 54049924036308238337 54049924036308238345 = 1 := by
  decide

end Fleet661
