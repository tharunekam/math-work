prelude
import TwoOrbitSizes

namespace A154258.ThirdFactor

/-- Apply the two-orbit classification with the actual gcd and quotient
hypotheses arising after preserving the first exceptional period. -/
theorem allowed_of_gcd (d e : Nat) (hd : 0 < d) (hde : d ≤ e)
    (hsum : d*e ≤ 2*(d+e)) (hq : e / Nat.gcd d e ≤ 2) : Allowed d e := by
  let g := Nat.gcd d e
  let a := d / g
  let b := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have h₁ : g*a = d := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left d e))
  have h₂ : g*b = e := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right d e))
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at h₁
    omega
  have hab : a ≤ b := Nat.div_le_div_right hde
  have hb : b ≤ 2 := hq
  have hc : g*(g*a*b) ≤ g*(2*(a+b)) := calc
    g*(g*a*b) = (g*a)*(g*b) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ 2*(g*a+g*b) := by simpa only [h₁,h₂] using hsum
    _ = g*(2*(a+b)) := by
      simp only [Nat.mul_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have h := allowed_of_reduced g a b hg ha hab hb (Nat.le_of_mul_le_mul_left hc hg)
  simpa only [h₁,h₂] using h

theorem allowed_either_order (d e : Nat) (hd : 0 < d) (he : 0 < e)
    (hsum : d*e ≤ 2*(d+e)) (hq₁ : d / Nat.gcd d e ≤ 2) (hq₂ : e / Nat.gcd d e ≤ 2) :
    Allowed d e ∨ Allowed e d := by
  rcases Nat.le_total d e with h | h
  · exact Or.inl (allowed_of_gcd d e hd h hsum hq₂)
  · refine Or.inr (allowed_of_gcd e d he h ?_ ?_)
    · simpa only [Nat.mul_comm e d, Nat.add_comm e d] using hsum
    · simpa only [Nat.gcd_comm e d] using hq₁

end A154258.ThirdFactor

#print axioms A154258.ThirdFactor.allowed_of_gcd
#print axioms A154258.ThirdFactor.allowed_either_order
