import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace Erdos470Work.PrefixArithmetic

open ArithmeticFunction

/-- A common divisor of a known product and its divisor sum must survive in the excess. -/
theorem common_excess {a s r t e d : ℕ} (ha : d ∣ a) (hs : d ∣ s)
    (h : s*t = a*r+e) : d ∣ e := by
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd ha r)).mpr
  rw [← h]
  exact Nat.dvd_mul_right_of_dvd hs t

/-- The reduced congruence for a unitary prefix. For the divisor-sum search,
    a = 2X, s = σ(X), r is the missing cofactor, and t = σ(r). -/
theorem prefix_filter {a s r t e : ℕ} (ha : 0 < a) (h : s*t = a*r+e) :
    let d := a.gcd s
    d ∣ e ∧ (a/d).Coprime (s/d) ∧ s/d ∣ a/d*r + e/d := by
  dsimp only
  let d := a.gcd s
  have had : d ∣ a := Nat.gcd_dvd_left _ _
  have hsd : d ∣ s := Nat.gcd_dvd_right _ _
  have hed : d ∣ e := common_excess had hsd h
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  refine ⟨hed,Nat.gcd_div_gcd_div_gcd_of_pos_left ha,t,?_⟩
  change a/d*r + e/d = s/d*t
  apply Nat.eq_of_mul_eq_mul_left hd
  calc
    d*(a/d*r+e/d) = (d*(a/d))*r + d*(e/d) := by ring
    _ = a*r+e := by rw [Nat.mul_div_cancel' had, Nat.mul_div_cancel' hed]
    _ = s*t := h.symm
    _ = d*(s/d*t) := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' hsd]

/-- At exponent one the final-prime test is a single exact divisibility test. -/
theorem linear_terminal_iff {s e c p : ℕ} (hc : s ≤ c) (he : e ≤ s) :
    s*(p+1) = c*p+e ↔ (c-s)*p = s-e := by
  have hmul : c*p = s*p+(c-s)*p := by
    calc
      c*p = (s+(c-s))*p := congrArg (fun u : ℕ => u*p) (by omega)
      _ = _ := Nat.add_mul _ _ _
  rw [hmul,Nat.mul_add,Nat.mul_one]
  omega

theorem reject_linear {s e c : ℕ} (hc : s ≤ c) (he : e ≤ s)
    (h : ¬ c-s ∣ s-e) (p : ℕ) : s*(p+1) ≠ c*p+e := by
  intro eqn
  exact h ⟨p,((linear_terminal_iff hc he).mp eqn).symm⟩

end Erdos470Work.PrefixArithmetic
