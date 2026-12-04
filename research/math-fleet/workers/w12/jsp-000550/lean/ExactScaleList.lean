import CenteredFive
import IntervalDefect
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A constant-size, kernel-checkable integral-scale certificate for one direction. -/
namespace JSP550Exact
open JSP550Search JSP550Defect Finset

def A (a b p q : ℤ) := a*p^5-b*q^5
def B (a b p q : ℤ) := -5*(a*p^3-b*q^3)
def C (a b p q : ℤ) := 4*(a*p-b*q)

/-- Rounding can introduce extra proposed scales; every exact nonnegative
root is retained. Negative or nonsquare discriminants yield the empty list. -/
def scales (a b p q : ℤ) : List ℤ :=
  let u := A a b p q
  let v := B a b p q
  let D := v^2 - 4*u*(C a b p q)
  let w := Int.sqrt D
  if w^2 ≠ D then [] else
    [Int.sqrt ((w-v)/(2*u)), Int.sqrt ((-w-v)/(2*u))]

theorem exact_scale_mem {a b p q d : ℤ} (hd : 0 ≤ d) (hu : A a b p q ≠ 0)
    (h : scalePolynomial a b p q (d^2) = 0) : d ∈ scales a b p q := by
  let u := A a b p q
  let v := B a b p q
  let D := v^2-4*u*C a b p q
  let w := 2*u*d^2+v
  have hD : D = w^2 := by
    dsimp [D,w,u,v,A,B,C]
    unfold scalePolynomial at h
    linear_combination -4*(a*p^5-b*q^5)*h
  have hs : Int.sqrt D = w.natAbs := by rw [hD, pow_two, Int.sqrt_eq]
  have hsq : (Int.sqrt D)^2 = D := by
    rw [hs, hD, pow_two, pow_two, ← Int.natCast_mul, Int.natAbs_mul_self]
  have hrd : Int.sqrt (d^2) = d := by rw [pow_two, Int.sqrt_eq, ← Int.eq_natAbs_of_nonneg hd]
  have hu2 : 2*u ≠ 0 := mul_ne_zero (by decide) hu
  have hdiv : (w-v)/(2*u) = d^2 := by
    rw [show w-v = (2*u)*d^2 by dsimp [w]; ring, Int.mul_ediv_cancel_left _ hu2]
  unfold scales
  change d ∈ (if (Int.sqrt D)^2 ≠ D then [] else
      [Int.sqrt ((Int.sqrt D-v)/(2*u)), Int.sqrt ((-Int.sqrt D-v)/(2*u))])
  simp only [hsq, ne_eq, not_true_eq_false, if_false, List.mem_cons, List.not_mem_nil, or_false]
  by_cases hw : 0 ≤ w
  · left
    rw [hs, ← Int.eq_natAbs_of_nonneg hw, hdiv, hrd]
  · right
    have hn : 0 ≤ -w := by omega
    have hneg : -((w.natAbs:ℕ):ℤ) = w := by
      have h₁ := Int.eq_natAbs_of_nonneg hn
      rw [Int.natAbs_neg] at h₁
      omega
    rw [hs, hneg, hdiv, hrd]

def coefficients : List (ℕ × ℕ) := [(1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4)]

private theorem has_coeff {n m : ℕ} (hnm : n < m) (h : lcmInterval m 5 = lcmInterval n 5) :
    ∃ z ∈ coefficients, z.1 * blockProduct m 5 = z.2 * blockProduct n 5 := by
  rcases five_collision_equations hnm h with h|h|h|h|h|h|h
  · exact ⟨(1,2),by decide,by simpa using h⟩
  · exact ⟨(1,3),by decide,by simpa using h⟩
  · exact ⟨(1,4),by decide,by simpa using h⟩
  · exact ⟨(1,6),by decide,by simpa using h⟩
  · exact ⟨(1,12),by decide,by simpa using h⟩
  · exact ⟨(2,3),by decide,h⟩
  · exact ⟨(3,4),by decide,h⟩

private theorem cast_prod (n : ℕ) : productFive (n:ℤ) = (blockProduct n 5 : ℤ) := by
  simp [productFive, blockProduct]
  ring

def good (p q : ℕ) : Bool := coefficients.all fun z =>
  let a := (z.1:ℤ)
  let b := (z.2:ℤ)
  decide (A a b p q ≠ 0) && (scales a b p q).all fun d =>
    decide (d*q < 3 ∨ d*p < d*q+5 ∨
      a*productFive (d*p-3) ≠ b*productFive (d*q-3))

/-- A single Boolean establishes absence of disjoint equal-LCM blocks on
this rational direction for every integral scale, with no height cap. -/
theorem good_sound {p q d n m : ℕ} (hgood : good p q = true) (hsep : n+5 ≤ m)
    (hdq : d*q = n+3) (hdp : d*p = m+3) : lcmInterval m 5 ≠ lcmInterval n 5 := by
  intro hh
  obtain ⟨z,hz,hprod⟩ := has_coeff (by omega) hh
  have hz' := List.all_eq_true.mp hgood z hz
  have ⟨ha,hall⟩ := Bool.and_eq_true_iff.mp hz'
  have hx : (d:ℤ)*q = (n:ℤ)+3 := by exact_mod_cast hdq
  have hy : (d:ℤ)*p = (m:ℤ)+3 := by exact_mod_cast hdp
  have hx' : (d:ℤ)*q-3 = n := by omega
  have hy' : (d:ℤ)*p-3 = m := by omega
  have hd : d ≠ 0 := by intro hh; simp [hh] at hdq
  have himp : (z.1:ℤ)*productFive ((d:ℤ)*p-3) = (z.2:ℤ)*productFive ((d:ℤ)*q-3) := by
    rw [hx', hy', cast_prod, cast_prod]
    exact_mod_cast hprod
  have hp := (scaled_product_eq_iff _ _ _ _ _ (by exact_mod_cast hd)).mp himp
  have hm := exact_scale_mem (Int.natCast_nonneg d) (of_decide_eq_true ha) hp
  have hc := of_decide_eq_true (List.all_eq_true.mp hall (d:ℤ) hm)
  change (d:ℤ)*q < 3 ∨ (d:ℤ)*p < (d:ℤ)*q+5 ∨ _ at hc
  omega

#print axioms exact_scale_mem
#print axioms good_sound

end JSP550Exact
