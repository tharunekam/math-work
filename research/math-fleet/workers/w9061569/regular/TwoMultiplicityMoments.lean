import Mathlib

namespace Erdos552

/-- Eliminate one multiplicity from the first and second spectral moments.
N denotes the number of nonprincipal eigenvalues, with multiplicity. -/
theorem two_multiplicity_modular_identity
    (N d p q m k t s u v : ℤ)
    (h0 : m*p+k*q=N)
    (h1 : m*t+k*s = -d)
    (h2 : m*u+k*v=(N+1)*d-d*d) :
    N*((q*t-p*s)*(q*d-v)+(q*u-p*v)*s) =
      q*d*((d-1)*(q*t-p*s)-(q*u-p*v)) := by
  have ha : m*(q*t-p*s) = -q*d-N*s := by
    linear_combination q*h1-s*h0
  have hb : m*(q*u-p*v) = N*(q*d-v)-q*d*(d-1) := by
    linear_combination q*h2-v*h0
  linear_combination -(q*t-p*s)*hb+(q*u-p*v)*ha

/-- A multiple strictly between the two adjacent nonzero multiples vanishes. -/
theorem two_multiplicity_integer_gap (M z : ℤ)
    (hM : 0 < M) (hd : M ∣ z)
    (hlo : -M < z) (hhi : z < M) : z=0 := by
  obtain ⟨a,ha⟩ := hd
  by_cases hp : 0 < a
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hM.le
    rw [mul_one, ← ha] at h
    omega
  · by_cases hn : a < 0
    · have h := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hM.le
      rw [← ha, mul_neg, mul_one] at h
      omega
    · have h : a=0 := by omega
      simp [ha,h]

/-- Once the modular defect vanishes, the two groups have identical
normalized trace-corrected second moments. -/
theorem two_multiplicity_sector_ledger
    (N d p q m k t s u v : ℤ)
    (hN : N ≠ 0)
    (h0 : m*p+k*q=N)
    (h1 : m*t+k*s = -d)
    (h2 : m*u+k*v=(N+1)*d-d*d)
    (hc : (d-1)*(q*t-p*s)=q*u-p*v) :
    u=p*d+(d-1)*t ∧ v=q*d+(d-1)*s := by
  have hw : m*(u-(d-1)*t)+k*(v-(d-1)*s)=N*d := by
    linear_combination h2-(d-1)*h1
  have hx : q*(u-(d-1)*t)=p*(v-(d-1)*s) := by
    linear_combination -hc
  have hu : N*(u-(d-1)*t-p*d)=0 := by
    linear_combination p*hw+k*hx-(u-(d-1)*t)*h0
  have hv : N*(v-(d-1)*s-q*d)=0 := by
    linear_combination q*hw-m*hx-(v-(d-1)*s)*h0
  have hu' := (mul_eq_zero.mp hu).resolve_left hN
  have hv' := (mul_eq_zero.mp hv).resolve_left hN
  constructor <;> linarith

/-- A one-root sector has only the principal root or minus one. -/
theorem two_multiplicity_singleton (d e : ℤ)
    (h : e*e=d+(d-1)*e) : e=d ∨ e = -1 := by
  have hp : (e-d)*(e+1)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hp with h | h <;> omega

/-- Exact fourth moment in a two-root group. -/
theorem two_multiplicity_pair_fourth (x y : ℝ) :
    2*(x^4+y^4)=(x^2+y^2)^2+2*(x+y)^2*(x^2+y^2)-(x+y)^4 := by
  ring

/-- Exact fourth moment in a three-root group. -/
theorem two_multiplicity_triple_fourth (x y z : ℝ) :
    6*(x^4+y^4+z^4)=3*(x^2+y^2+z^2)^2+
      8*(x+y+z)*(x^3+y^3+z^3)-
      6*(x+y+z)^2*(x^2+y^2+z^2)+(x+y+z)^4 := by
  ring

/-- Clear the factor of two in the fixed-offset order and divide the
fourth-moment numerator by the multiplicity denominator. -/
theorem two_multiplicity_quartic_remainder (d a b : ℤ) :
    4*d*(d-1)*(a*d+b+2) =
    (2*d*d+(a-2)*d+b-2)*(2*a*d+2*b+4-a*a) +
      a*(a*a-2*a-4*b)*d-(b-2)*(2*b+4-a*a) := by
  ring

/-- The linear coefficient of the remainder cannot vanish at a half-integer
band slope. -/
theorem two_multiplicity_odd_slope (a b : ℤ) (ha : a % 2=1) :
    a*(a*a-2*a-4*b) ≠ 0 := by
  have hne : a ≠ 0 := by omega
  intro hz
  have h := (mul_eq_zero.mp hz).resolve_left hne
  let k := a/2
  have hk : a=2*k+1 := by dsimp [k]; omega
  rw [hk] at h
  have h4 : 4*(k*k-b)=1 := by nlinarith only [h]
  omega

end Erdos552

#print axioms Erdos552.two_multiplicity_modular_identity
#print axioms Erdos552.two_multiplicity_integer_gap
#print axioms Erdos552.two_multiplicity_sector_ledger
#print axioms Erdos552.two_multiplicity_singleton
#print axioms Erdos552.two_multiplicity_pair_fourth
#print axioms Erdos552.two_multiplicity_triple_fourth
#print axioms Erdos552.two_multiplicity_quartic_remainder
#print axioms Erdos552.two_multiplicity_odd_slope
