import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

namespace A226014

theorem reduced_semiprime_factors (g u v : ℕ) (h : u.Coprime v) :
    (g*u*v+u+v).Coprime (u*v) := by
  have su : (g*u*v+u+v).Coprime u := by
    have eq : g*u*v+u+v = v + (g*v+1)*u := by ring
    rw [eq, Nat.coprime_add_mul_right_left]
    exact h.symm
  have sv : (g*u*v+u+v).Coprime v := by
    have eq : g*u*v+u+v = u + (g*u+1)*v := by ring
    rw [eq, Nat.coprime_add_mul_right_left]
    exact h
  exact su.mul_right sv

theorem gcd_product_predecessor_reduced (g u v : ℕ) (h : u.Coprime v) :
    Nat.gcd ((g*u+1)*(g*v+1)-1) (Nat.lcm (g*u) (g*v)) = g := by
  have expand : (g*u+1)*(g*v+1) = g*(g*u*v+u+v)+1 := by ring
  have co : Nat.gcd (g*u*v+u+v) (u*v) = 1 := reduced_semiprime_factors g u v h
  rw [expand, Nat.add_sub_cancel, Nat.lcm_mul_left, h.lcm_eq_mul, Nat.gcd_mul_left, co, Nat.mul_one]

theorem gcd_product_predecessor (a b : ℕ) (ha : 0 < a) :
    Nat.gcd ((a+1)*(b+1)-1) (Nat.lcm a b) = Nat.gcd a b := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨u, hu⟩ : g ∣ a := Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ : g ∣ b := Nat.gcd_dvd_right a b
  have reduced : u.Coprime v := by
    change Nat.gcd u v = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * Nat.gcd u v = Nat.gcd (g*u) (g*v) := (Nat.gcd_mul_left _ _ _).symm
      _ = g := by rw [← hu, ← hv]
      _ = g * 1 := (Nat.mul_one g).symm
  change _ = g
  rw [hu, hv]
  exact gcd_product_predecessor_reduced g u v reduced

end A226014

#print axioms A226014.gcd_product_predecessor
