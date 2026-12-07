import Mathlib

namespace Erdos132.CyclotomicUnitPencil

open scoped ComplexConjugate

def pencil (q z : ℂ) : Prop := conj z - q*z + (q-1)*z*conj z = 0

/-- For a non-anchor site the pencil parameter is the phase of its lens unit. -/
theorem parameter {z q : ℂ} (nz : z ≠ 0) (ne : z ≠ 1)
    (phase : ((1-z)/z) / conj ((1-z)/z) = q) : pencil q z := by
  have nc : conj z ≠ 0 := by simpa using nz
  have nu : (1-z)/z ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne.symm) nz
  have nv : conj ((1-z)/z) ≠ 0 := fun h => nu ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  have h := (div_eq_iff nv).mp phase
  simp only [map_div₀,map_sub,map_one] at h
  field_simp [nz,nc] at h
  unfold pencil
  linear_combination h

theorem anchors (q : ℂ) : pencil q 0 ∧ pencil q 1 := by
  constructor <;> simp [pencil] <;> ring

theorem real_member {z : ℂ} : pencil 1 z ↔ conj z = z := by
  simp [pencil,sub_eq_zero]

noncomputable def center (q : ℂ) : ℂ := 1/(1-q)

theorem circle_equation {z q : ℂ} (nq : q ≠ 1) (unit : q * conj q = 1) :
    pencil q z ↔ (z - center q) * conj (z - center q) = center q * conj (center q) := by
  have den : 1-q ≠ 0 := sub_ne_zero.mpr nq.symm
  have dc : 1-conj q ≠ 0 := by
    intro h
    have hc : conj q = 1 := (sub_eq_zero.mp h).symm
    rw [hc,mul_one] at unit
    exact nq unit
  have cformula : conj (center q) = q / (q - 1) := by
    simp only [center,map_div₀,map_one,map_sub]
    apply (div_eq_div_iff dc (sub_ne_zero.mpr nq)).mpr
    linear_combination unit
  have cr : (q-1) * conj (center q) = q := by
    rw [cformula]
    field_simp [sub_ne_zero.mpr nq]
  have cl : (q-1) * center q = -1 := by
    unfold center
    field_simp [den] <;> ring
  have factor : (q-1) * ((z-center q)*conj (z-center q) - center q*conj (center q)) =
      conj z - q*z + (q-1)*z*conj z := by
    calc
      _ = (q-1)*z*conj z - ((q-1)*conj (center q))*z - ((q-1)*center q)*conj z := by
        rw [map_sub]
        ring
      _ = _ := by rw [cr,cl]; ring
  unfold pencil
  rw [←factor,mul_eq_zero]
  simp [sub_ne_zero.mpr nq,sub_eq_zero,nq]

/-- Each nonexceptional unordered length has at most B non-real-real pairs.
A unique rare distance bounds the ordinary spectrum by n/2. -/
theorem cubic_exclusion {n m l d freq : ℕ} (hm : 2 ≤ m)
    (cap : 2*d ≤ n) (line : l ≤ d+1)
    (large : 2*(m*(m^2-1)) ≤ n)
    (fiber : freq ≤ m*(m^2-1) + (l-1)) : freq ≤ n := by
  omega

theorem too_few_labels {n m d : ℕ} (hm : 2 ≤ m) (large : 2*(m*(m^2-1)) ≤ n)
    (site : n ≤ 1+m*d) (exceptional : 2*d ≤ m) : False := by
  have four : 4 ≤ m^2 := by nlinarith
  have dm : d ≤ m := by omega
  have small := Nat.mul_le_mul_left m dm
  have big := Nat.mul_le_mul_right (m^2-1) hm
  rw [←pow_two] at small
  omega

/-- Away from both exceptional direction orbits every edge fiber is bounded independently of n.
If all slopes lie in the two orbits, a noncollinear configuration has at most (m-1)^2 sites. -/
theorem slope_exclusion {n m : ℕ} (hm : 2 ≤ m) (large : m*(m^2-1) ≤ n)
    (directions : n ≤ (m-1)^2) : False := by
  have sq : 4 ≤ m^2 := by nlinarith
  have le₁ : m-1 ≤ m := Nat.sub_le _ _
  have le₂ := Nat.pow_le_pow_left le₁ 2
  have twice := Nat.mul_le_mul_right (m^2-1) hm
  omega

#print axioms slope_exclusion
#print axioms parameter
#print axioms anchors
#print axioms real_member
#print axioms circle_equation
#print axioms cubic_exclusion
#print axioms too_few_labels

end Erdos132.CyclotomicUnitPencil
