import BoseWindowPolynomial
import Mathlib.Algebra.Polynomial.Expand

namespace W91.BoseOneOmission

open Polynomial W91.BoseCriticalMoment

noncomputable section

variable {E : Type*} [Field E]

/-- The active part of the product after choosing the constant term
at omitted indices. The sign is attached independently at each site. -/
def active (x y : E) (t : Finset ℕ) : Polynomial E :=
  ∏ i ∈ t, (-C (x^i)-C (y^i)*X)

theorem active_degree (x y : E) (t : Finset ℕ) :
    (active x y t).natDegree≤t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [active]
  | @insert i t hi ih =>
    have hh : (-C (x^i)-C (y^i)*X).natDegree≤1 := by compute_degree
    simpa only [active,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.add_comm]
      using Polynomial.natDegree_mul_le.trans (Nat.add_le_add hh ih)

theorem active_expansion (x y : E) (r L : ℕ) :
    windowPoly x y (r+1) L =
      ∑ t ∈ (Finset.range L).powerset, (expand E r (active x y t))*X^t.card := by
  classical
  let f (i : ℕ) : Polynomial E := expand E r (-C (x^i)-C (y^i)*X)*X
  calc
    windowPoly x y (r+1) L = ∏ i ∈ Finset.range L, (f i+1) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [f,map_sub,map_neg,map_mul,expand_C,expand_X,pow_succ]
      ring
    _ = ∑ t ∈ (Finset.range L).powerset, (expand E r (active x y t))*X^t.card := by
      rw [Finset.prod_add f (fun _ => 1)]
      apply Finset.sum_congr rfl
      intro t _
      simp [f,active,Finset.prod_mul_distrib]

/-- If k sites are active and b of them supply the high exponent, the
critical exponent forces exactly one omitted site and b=r. -/
theorem unique_active_degree (r k b : ℕ) (hr : 2≤r) (hk : k≤2*r+1)
    (hb : b≤k) (h : k+r*b=r*(r+2)) : k=2*r ∧ b=r := by
  have he : b=r := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hh := Nat.mul_le_mul_left r (show b+1≤r by omega)
      nlinarith
    · have hh := Nat.mul_le_mul_left r (show r+1≤b by omega)
      nlinarith
  subst b
  constructor <;> nlinarith

private theorem active_coeff (x y : E) (r : ℕ) (hr : 2≤r) (t : Finset ℕ)
    (hk : t.card≤2*r+1) :
    (expand E r (active x y t)*X^t.card).coeff (r*(r+2)) =
      if t.card=2*r then (active x y t).coeff r else 0 := by
  have hrp : 0 < r := by omega
  have hle : t.card≤r*(r+2) := by nlinarith
  rw [coeff_mul_X_pow',if_pos hle,coeff_expand hrp]
  by_cases hk' : t.card=2*r
  · have he : r*(r+2)-t.card=r*r := by rw [hk']; exact Nat.sub_eq_of_eq_add (by ring)
    rw [if_pos hk',he,if_pos (show r ∣ r*r from ⟨r,rfl⟩),Nat.mul_div_cancel_left _ hrp]
  · rw [if_neg hk']
    split_ifs with hdiv
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      apply (active_degree x y t).trans_lt
      by_contra hle'
      have hb : (r*(r+2)-t.card)/r≤t.card := by omega
      have hm := Nat.div_mul_cancel hdiv
      have heq : t.card+r*((r*(r+2)-t.card)/r)=r*(r+2) := by
        rw [Nat.mul_comm r _,hm]
        omega
      exact hk' (unique_active_degree r t.card _ hr hk hb heq).1
    · rfl

/-- The scalar that controls the 2q−1 window is precisely the sum of
the middle coefficients over choices omitting a single site (q=r+1). -/
theorem critical_coefficient_one_omission (x y : E) (r : ℕ) (hr : 2≤r) :
    (windowPoly x y (r+1) (2*r+1)).coeff (r*(r+2)) =
    ∑ t ∈ (Finset.range (2*r+1)).powersetCard (2*r), (active x y t).coeff r := by
  classical
  rw [active_expansion,finsetSum_coeff]
  calc
    ∑ t ∈ (Finset.range (2*r+1)).powerset, (expand E r (active x y t)*X^t.card).coeff (r*(r+2)) =
        ∑ t ∈ (Finset.range (2*r+1)).powerset, if t.card=2*r then (active x y t).coeff r else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      apply active_coeff x y r hr
      simpa using Finset.card_le_card (Finset.mem_powerset.mp ht)
    _ = ∑ t ∈ (Finset.range (2*r+1)).powersetCard (2*r), (active x y t).coeff r := by
      rw [← Finset.sum_filter]
      congr 1
      ext t
      simp

end

end W91.BoseOneOmission
