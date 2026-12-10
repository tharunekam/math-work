import Mathlib

namespace Erdos552

theorem fan_weighted_reciprocity {V : Type*} (S : Finset V)
    (A : V → V → ℤ) (w : V → ℤ) (hs : ∀ x y, A x y = A y x) :
    (∑ x ∈ S, ∑ y ∈ S, A x y * w y) =
      ∑ y ∈ S, w y * (∑ x ∈ S, A y x) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [hs x y, mul_comm]

theorem fan_integer_defect_nonneg (a eta : ℤ) (he : eta = 0 ∨ eta = 1) :
    0 ≤ a*a-a*eta := by
  rcases he with he | he
  · rw [he]
    nlinarith [sq_nonneg a]
  · rw [he]
    by_cases ha : a ≤ 0
    · have hh := mul_nonneg_of_nonpos_of_nonpos ha (show a-1 ≤ 0 by omega)
      nlinarith only [hh]
    · have hh := mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-1 by omega)
      nlinarith only [hh]

theorem fan_weighted_overlap {V : Type*} (S : Finset V)
    (z n p : V → ℤ) (M : ℤ)
    (hz : ∀ x ∈ S, 0 ≤ z x) (hM : ∀ x ∈ S, z x ≤ M)
    (hn : ∀ x ∈ S, n x ≤ 1+p x) (hp : ∀ x ∈ S, 0 ≤ p x) :
    (∑ x ∈ S, z x*n x) ≤ (∑ x ∈ S, z x)+M*(∑ x ∈ S, p x) := by
  calc
    (∑ x ∈ S, z x*n x) ≤ ∑ x ∈ S, (z x+M*p x) := by
      apply Finset.sum_le_sum
      intro x hx
      have h₁ := mul_le_mul_of_nonneg_left (hn x hx) (hz x hx)
      have h₂ := mul_le_mul_of_nonneg_right (hM x hx) (hp x hx)
      linarith only [h₁, h₂, show z x*(1+p x) = z x+z x*p x by ring]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem fan_positive_leading_coefficient (t s u I b K Q : ℤ)
    (hb : b=t-u) (hK : K=s-t*t-1+u*b)
    (hQ : Q=t*(t+1)+t*u*u+(2*(s-1)-2*t*t-3*t)*u) :
    (b-u)*(s-1-t-t*b)-K*t+u*(t-I-1)=t-(1+I)*u-Q := by
  subst b
  subst K
  subst Q
  ring

theorem fan_positive_budget (q t u I R ell a m Q C E : ℤ)
    (hq : 0 ≤ q) (hu : 1 ≤ u) (hI : I=0 ∨ I=1)
    (hR : 0 ≤ R) (hl : 0 ≤ ell) (ha : a ≤ m)
    (hg : Q < t-2*u) (hsize : E-C < q)
    (hbudget : (t-(1+I)*u-Q)*q+2*u*R+(3*u-I-1)*ell+u*(m-a) ≤ E-C) :
    False := by
  have hgap : 1 ≤ t-(1+I)*u-Q := by
    rcases hI with h | h
    · rw [h]; omega
    · rw [h]; omega
  have hcoef : 0 ≤ 3*u-I-1 := by
    rcases hI with h | h
    · omega
    · omega
  have h₁ := mul_le_mul_of_nonneg_right hgap hq
  have h₂ := mul_nonneg (show 0 ≤ 2*u by omega) hR
  have h₃ := mul_nonneg hcoef hl
  have h₄ := mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ m-a by omega)
  linarith only [h₁,h₂,h₃,h₄,hbudget,hsize]

theorem fan_positive_square_coefficient (r t b s j : ℤ)
    (ht : t=r*r) (hb : b=t-r)
    (hs : 2*(s-1)=2*t+2*t*b+b+4*j) :
    t*(t+1)+t*r*r+(2*(s-1)-2*t*t-3*t)*r=4*r*j := by
  rw [hs]
  subst b
  subst t
  ring

end Erdos552

#print axioms Erdos552.fan_weighted_reciprocity
#print axioms Erdos552.fan_integer_defect_nonneg
#print axioms Erdos552.fan_weighted_overlap
#print axioms Erdos552.fan_positive_leading_coefficient
#print axioms Erdos552.fan_positive_budget
#print axioms Erdos552.fan_positive_square_coefficient
