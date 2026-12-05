import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace Erdos132.RationalOneModFour

/-- Strip the entire (possibly negative) power of two from a rational. -/
def unitPart (q : ℚ) : ℚ := q / (2 : ℚ)^(padicValRat 2 q)

/-- For a rational 2-adic unit N/B in lowest terms, B is odd, so B mod 4
is its own multiplicative inverse. This expression also excludes zero. -/
def UnitOneModFour (q : ℚ) : Prop :=
  (unitPart q).num * ((unitPart q).den : ℤ) % 4 = 1

theorem nonzero_of_residue {q : ℚ} (residue : UnitOneModFour q) : q ≠ 0 := by
  rintro rfl
  norm_num [UnitOneModFour, unitPart] at residue

/-- Allow negative valuation by using the integer power 2^k as a rational. -/
theorem represents {q : ℚ} (even : Even (padicValRat 2 q)) (residue : UnitOneModFour q) :
    ∃ c : ℤ, ∃ t : ℚ, q = (4*(c : ℚ)+1)*t^2 := by
  obtain ⟨k,hk⟩ := even
  let w := unitPart q
  let c : ℤ := (w.num*(w.den : ℤ)-1)/4
  have rem : w.num*(w.den : ℤ)%4=1 := residue
  have coeff : w.num*(w.den : ℤ) = 4*c+1 := by
    dsimp [c]
    omega
  have coeffQ : (w.num : ℚ)*(w.den : ℚ) = 4*(c : ℚ)+1 := by exact_mod_cast coeff
  have den : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_ne_zero
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have exp : (2 : ℚ)^(padicValRat 2 q) = ((2 : ℚ)^k)^2 := by
    rw [hk,zpow_add₀ two,pow_two]
  refine ⟨c,(2 : ℚ)^k/(w.den : ℚ),?_⟩
  calc
    q = w*(2 : ℚ)^(padicValRat 2 q) := (div_mul_cancel₀ q (zpow_ne_zero _ two)).symm
    _ = w*((2 : ℚ)^k)^2 := by rw [exp]
    _ = ((w.num : ℚ)/(w.den : ℚ))*((2 : ℚ)^k)^2 :=
      congrArg (fun v : ℚ => v*((2 : ℚ)^k)^2) w.num_div_den.symm
    _ = ((w.num : ℚ)*(w.den : ℚ))*((2 : ℚ)^k/(w.den : ℚ))^2 := by
      field_simp [den] <;> ring
    _ = _ := by rw [coeffQ]

end Erdos132.RationalOneModFour

#print axioms Erdos132.RationalOneModFour.nonzero_of_residue
#print axioms Erdos132.RationalOneModFour.represents
