import Mathlib

namespace Erdos25Fiber

/-- After refining a cylinder to a fiber modulo L, its quotient period divides
the unsmoothed factor, even when the two factors have a common prime. -/
theorem quotient_period_dvd {m t L : ℕ} (Lpos : 0 < L) (hm : m ∣ L) :
    Nat.lcm (m * t) L / L ∣ t := by
  have mult : m * t ∣ L * t := by
    obtain ⟨z, hz⟩ := hm
    exact ⟨z, by rw [hz]; ring⟩
  have h : Nat.lcm (m*t) L ∣ L * t := Nat.lcm_dvd mult (dvd_mul_right L t)
  have factor : Nat.lcm (m*t) L / L * L = Nat.lcm (m*t) L :=
    Nat.div_mul_cancel (Nat.dvd_lcm_right _ _)
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left Lpos
  calc
    L*t = Nat.lcm (m*t) L*k := hk
    _ = (Nat.lcm (m*t) L/L*L)*k := by rw [factor]
    _ = L*(Nat.lcm (m*t) L/L*k) := by ring

/-- There is no rounding correction at the activation boundary on a fiber. -/
theorem fiber_activation {b L j u : ℕ} (hb : b < L) :
    L*u ≤ b+L*j ↔ u ≤ j := by
  constructor
  · intro active
    by_contra! h
    have step : L*(j+1) ≤ L*u := Nat.mul_le_mul_left L h
    rw [Nat.mul_add, Nat.mul_one] at step
    omega
  · intro h
    exact (Nat.mul_le_mul_left L h).trans (Nat.le_add_left _ _)

/-- Restricting the ambient interval introduces only a floor in the fiber length. -/
theorem fiber_upper {b L j X : ℕ} (Lpos : 0 < L) (upto : b+L*j ≤ X) :
    j ≤ X/L := by
  apply (Nat.le_div_iff_mul_le Lpos).2
  rw [Nat.mul_comm]
  omega

#print axioms quotient_period_dvd
#print axioms fiber_activation
#print axioms fiber_upper

end Erdos25Fiber
