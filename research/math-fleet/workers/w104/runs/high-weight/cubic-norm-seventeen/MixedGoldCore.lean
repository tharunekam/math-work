import Mathlib

namespace MathFleet.W104.MixedGold
variable {F : Type*} [Field F]

def twistedDerivative (psi : F → F) (H : ℕ) (z : F) : F :=
  psi z * z^(H+1) + psi (z+1) * (z+1)^(H+1)

theorem gold_derivative_of_frobenius (x : F) (H : ℕ)
    (h2 : (2 : F) = 0) (hf : (x+1)^H = x^H+1) :
    x^(H+1)+(x+1)^(H+1) = x^H+x+1 := by
  simp only [pow_succ, hf]
  linear_combination (x^H*x)*h2

theorem constant_on_offset (psi : F → F) (H : ℕ) (x a : F)
    (h2 : (2 : F) = 0)
    (ha : a^H = a)
    (hadd : (x+a)^H = x^H+a^H)
    (hplus : (x+a+1)^H = (x+a)^H+1)
    (hc : psi (x+a) = 1) (hc1 : psi (x+a+1) = 1) :
    twistedDerivative psi H (x+a) = x^H+x+1 := by
  simp only [twistedDerivative, hc, hc1, one_mul]
  rw [gold_derivative_of_frobenius (x+a) H h2 hplus, hadd, ha]
  linear_combination a*h2

theorem mixed_pair (psi : F → F) (H : ℕ) (x y w : F)
    (hy : psi y = 1) (hy1 : psi (y+1) = w)
    (heq : x^H+x+1 = y^(H+1)+w*(y+1)^(H+1)) :
    twistedDerivative psi H y = x^H+x+1 := by
  simp only [twistedDerivative, hy, hy1, one_mul]
  exact heq.symm

theorem mixed_pair_disjoint (psi : F → F) (s : Set F) (y w : F)
    (hclosed : ∀ a ∈ s, a+1 ∈ s)
    (hc : ∀ a ∈ s, psi a = 1)
    (hy : psi (y+1) = w) (hw : w ≠ 1) :
    y ∉ s ∧ y+1 ∉ s := by
  constructor
  · intro h
    exact hw (hy.symm.trans (hc _ (hclosed _ h)))
  · intro h
    exact hw (hy.symm.trans (hc _ h))

#print axioms gold_derivative_of_frobenius
#print axioms constant_on_offset
#print axioms mixed_pair
#print axioms mixed_pair_disjoint

end MathFleet.W104.MixedGold
