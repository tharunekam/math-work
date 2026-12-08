import Mathlib

namespace Erdos132.TwoLabelChar3

def gram {F : Type*} [CommRing F] (a b c d e f : F) : F :=
  let p := a+b-d
  let q := a+c-e
  let r := b+c-f
  8*a*b*c-2*a*r^2-2*b*q^2-2*c*p^2+2*p*q*r

/-- Every two-label anchored four-site Gram polynomial divides the
same nonzero characteristic-three exceptional-ratio polynomial. The
64 branches are exact integer polynomial identities modulo three. -/
theorem gram_factor {F : Type*} [CommRing F] (h3 : (3:F)=0)
    (r : F) (a b c d e f : Bool) :
    ∃ q : F,
      gram (if a then r else 1) (if b then r else 1)
        (if c then r else 1) (if d then r else 1)
        (if e then r else 1) (if f then r else 1) * q =
      r^3*(r+1)^2*(r^2+1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f
  · refine ⟨(1)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + (1)*r^7, ?_⟩
    simp [gram] <;> linear_combination ((1)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (1)*r^7) * h3
  · refine ⟨(1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1) + (-1)*r^1 + (-1)*r^2 + (-1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + (1)*r^7, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(-1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(-1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + (1)*r^7, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1) + (-1)*r^1 + (-1)*r^2 + (-1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((1)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7) * h3
  · refine ⟨(1)*r^2 + (-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(-1)*r^1 + (-1)*r^2 + (-1)*r^3 + (-1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + (1)*r^7, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1) + (-1)*r^1 + (-1)*r^2 + (-1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((1)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1)*r^3 + (1)*r^5, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^5 + (-1)*r^7) * h3
  · refine ⟨(-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((1)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7) * h3
  · refine ⟨(1) + (-1)*r^1 + (-1)*r^2 + (-1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((2)*r^2 + (-3)*r^3 + (-2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1)*r^3 + (-1)*r^4 + (-1)*r^5 + (-1)*r^6 + (1)*r^7, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1)*r^2 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (2)*r^6 + (-1)*r^7) * h3
  · refine ⟨(1)*r^2 + (-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1)*r^2 + (-1)*r^3 + (-1)*r^4 + (-1)*r^5 + (1)*r^6, ?_⟩
    simp [gram] <;> linear_combination ((-1)*r^3 + (2)*r^4 + (-2)*r^5 + (-2)*r^6 + (-3)*r^7 + (2)*r^8) * h3
  · refine ⟨(1) + (-1)*r^1 + (-1)*r^2 + (-1)*r^3 + (1)*r^4, ?_⟩
    simp [gram] <;> linear_combination ((1)*r^3 + (-2)*r^4 + (-2)*r^5 + (-2)*r^6 + (1)*r^7) * h3

theorem no_nonexceptional_four {F : Type*} [Field F] (h3 : (3:F)=0)
    (r : F) (hr : r ≠ 0) (hp : r+1 ≠ 0) (hq : r^2+1 ≠ 0)
    (a b c d e f : Bool)
    (h : gram (if a then r else 1) (if b then r else 1)
        (if c then r else 1) (if d then r else 1)
        (if e then r else 1) (if f then r else 1)=0) : False := by
  obtain ⟨z,hz⟩ := gram_factor h3 r a b c d e f
  rw [h, zero_mul] at hz
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hr) (pow_ne_zero 2 hp)) hq) hz.symm

end Erdos132.TwoLabelChar3

#print axioms Erdos132.TwoLabelChar3.gram_factor
#print axioms Erdos132.TwoLabelChar3.no_nonexceptional_four
