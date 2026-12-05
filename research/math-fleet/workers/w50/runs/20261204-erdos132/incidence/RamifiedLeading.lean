import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

namespace Erdos132.RamifiedLeading

variable {R F : Type*} [CommRing R] [Field F]

/-- A norm has the displayed order, and its first unit coefficient has the
displayed residue. -/
def Leading (rho : R →+* F) (pi q : R) (k : Nat) (d : F) : Prop :=
  ∃ u : R, q = pi^k*u ∧ rho u = d

private theorem factor (pi : R) {a b : Nat} (h : a < b) :
    ∃ v : Nat, pi^b = pi^a*pi*pi^v := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b from h)
  exact ⟨v, by rw [hv,pow_add,pow_succ]⟩

/-- With u=x+y at depth k and y at depth j, the residue of the squared
norm at order 2k is the square of the u-digit whenever 2k<e+2j. -/
theorem sum_first (rho : R →+* F) (pi unit a b : R) (e k j : Nat)
    (htwo : (2:R) = pi^e*unit) (zero : rho pi = 0)
    (first : k+k < e+j+j) :
    Leading rho pi ((pi^k*a - pi^j*b)^2+(pi^j*b)^2) (k+k) ((rho a)^2) := by
  obtain ⟨t, ht⟩ := factor pi (show k+k < e+k+j from by omega)
  obtain ⟨v, hv⟩ := factor pi first
  refine ⟨a^2+pi*(pi^v*unit*b^2-pi^t*unit*a*b), ?_, ?_⟩
  · calc (pi^k*a - pi^j*b)^2 + (pi^j*b)^2 =
            (pi^k*a)^2 - (2:R)*(pi^k*a)*(pi^j*b) + (2:R)*(pi^j*b)^2 := by ring
         _ = pi^(k+k)*a^2-pi^(e+k+j)*unit*a*b+pi^(e+j+j)*unit*b^2 := by
           rw [htwo]
           simp only [pow_add]
           ring
         _ = _ := by rw [ht,hv]; ring
  · simp only [map_add,map_mul,map_pow,zero,zero_mul,add_zero]

/-- When e+2j<2k the residue of the norm is the square of the y-digit,
multiplied by the fixed residue of 2/pi^e. -/
theorem second_first (rho : R →+* F) (pi unit a b : R) (e k j : Nat)
    (htwo : (2:R) = pi^e*unit) (zero : rho pi = 0) (first : e+j+j < k+k) :
    Leading rho pi ((pi^k*a - pi^j*b)^2+(pi^j*b)^2) (e+j+j) (rho unit * (rho b)^2) := by
  obtain ⟨t, ht⟩ := factor pi (show e+j+j < e+k+j from by omega)
  obtain ⟨v, hv⟩ := factor pi first
  refine ⟨unit*b^2+pi*(pi^v*a^2-pi^t*unit*a*b), ?_, ?_⟩
  · calc (pi^k*a - pi^j*b)^2 + (pi^j*b)^2 =
            (pi^k*a)^2 - (2:R)*(pi^k*a)*(pi^j*b) + (2:R)*(pi^j*b)^2 := by ring
         _ = pi^(k+k)*a^2-pi^(e+k+j)*unit*a*b+pi^(e+j+j)*unit*b^2 := by
           rw [htwo]
           simp only [pow_add]
           ring
         _ = _ := by rw [ht,hv]; ring
  · simp only [map_add,map_mul,map_pow,zero,zero_mul,add_zero]

/-- At odd absolute ramification index the two types of digit have
disjoint norm orders. -/
theorem different_orders {e : Nat} (odd : Odd e) (k j : Nat) : k+k ≠ e+j+j := by
  obtain ⟨a,ha⟩ := odd
  omega

end Erdos132.RamifiedLeading

#print axioms Erdos132.RamifiedLeading.sum_first
#print axioms Erdos132.RamifiedLeading.second_first
#print axioms Erdos132.RamifiedLeading.different_orders
