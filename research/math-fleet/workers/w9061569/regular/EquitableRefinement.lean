import Mathlib

set_option maxHeartbeats 2000000

namespace Erdos552

theorem equitable_refine_consecutive (x : ℤ) : 0 ≤ x*(x-1) := by
  by_cases h : 1 ≤ x
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem equitable_refine_variance {V : Type*} (S : Finset V) (a : ℤ) (x : V → ℤ) :
    (2*a+1)*(∑ i ∈ S, x i) ≤
      (∑ i ∈ S, (x i)^2) + (S.card : ℤ)*a*(a+1) := by
  have h : 0 ≤ ∑ i ∈ S, (x i-a)*(x i-a-1) :=
    Finset.sum_nonneg (fun i _ => equitable_refine_consecutive (x i-a))
  have he : (∑ i ∈ S, (x i-a)*(x i-a-1)) =
      (∑ i ∈ S, (x i)^2) - (2*a+1)*(∑ i ∈ S, x i) +
        (S.card : ℤ)*a*(a+1) := by
    calc
      _ = ∑ i ∈ S, ((x i)^2-(2*a+1)*x i+a*(a+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp <;> ring
  linarith only [h, he]

theorem equitable_refine_variance_gap (m a s T r : ℤ)
    (hm : 0 ≤ m) (hs : s=m*a+r)
    (h : (2*a+1)*s ≤ T+m*a*(a+1)) :
    r*(m-r) ≤ m*T-s*s := by
  have h' := mul_le_mul_of_nonneg_left h hm
  rw [hs] at h' ⊢
  nlinarith only [h']

theorem equitable_refine_energy_scalar (f g q D : ℤ)
    (hf : 0 ≤ f) (hfD : f ≤ D) :
    f*f*(g-q) ≤ D*D*|g-q| := by
  have hD : 0 ≤ D := by omega
  have hsq : f*f ≤ D*D := by
    nlinarith only [mul_nonneg (show 0 ≤ D-f by omega) (show 0 ≤ D+f by omega)]
  calc
    f*f*(g-q) ≤ f*f*|g-q| :=
      mul_le_mul_of_nonneg_left (le_abs_self (g-q)) (mul_self_nonneg f)
    _ ≤ D*D*|g-q| := mul_le_mul_of_nonneg_right hsq (abs_nonneg _)

theorem equitable_refine_nonconstant_edge (f g : ℤ) (h : f ≠ g) : 1 ≤ (f-g)^2 := by
  rcases lt_or_gt_of_ne h with h' | h'
  · have h'' : f-g ≤ -1 := by omega
    nlinarith only [mul_nonneg (show 0 ≤ -(f-g)-1 by omega) (show 0 ≤ -(f-g)+1 by omega)]
  · have h'' : 1 ≤ f-g := by omega
    nlinarith only [mul_nonneg (show 0 ≤ f-g-1 by omega) (show 0 ≤ f-g+1 by omega)]

theorem equitable_refine_t28_block (nT n0 n1 : ℤ)
    (ht : 0 ≤ nT) (h0 : 0 ≤ n0) (h1 : 0 ≤ n1)
    (hd : nT+n0+n1=28) (hf : -10*nT+n1 = -4) :
    (nT=1 ∧ n0=21 ∧ n1=6) ∨ (nT=2 ∧ n0=10 ∧ n1=16) := by omega

theorem equitable_refine_t28_profiles (nT n0 n1 f eta : ℤ)
    (ht : 0 ≤ nT) (h0 : 0 ≤ n0) (h1 : 0 ≤ n1)
    (htype : (f = -10 ∧ eta=0) ∨ (f=0 ∧ eta=1) ∨ (f=1 ∧ eta=1))
    (hd : nT+n0+n1=24+f-eta) (hf : -10*nT+n1=8+4*(f-eta)) :
    (f = -10 ∧ nT=4 ∧ n0=2 ∧ n1=8) ∨
    (f=0 ∧ ((nT=0 ∧ n0=19 ∧ n1=4) ∨ (nT=1 ∧ n0=8 ∧ n1=14))) ∨
    (f=1 ∧ ((nT=0 ∧ n0=16 ∧ n1=8) ∨ (nT=1 ∧ n0=5 ∧ n1=18))) := by
  rcases htype with h | h | h <;> omega

theorem equitable_refine_five_classes (x a b : ℕ)
    (hx : 1 ≤ x) (hx' : x ≤ 15) (ha : a < b) (hb : b ≤ 5)
    (hs : x*a+(16-x)*b=24)
    (ht : 2 ∣ x) (hta : 6 ∣ x*a) (htb : 6 ∣ (16-x)*b)
    (hba : 4 ∣ x*(5-a)) (hbb : 4 ∣ (16-x)*(5-b)) :
    (x=4 ∧ a=0 ∧ b=2) ∨ (x=8 ∧ a=0 ∧ b=3) ∨ (x=12 ∧ a=1 ∧ b=3) := by
  have ha' : a ≤ 5 := by omega
  interval_cases x <;> interval_cases a <;> interval_cases b <;> norm_num at *

end Erdos552

#print axioms Erdos552.equitable_refine_consecutive
#print axioms Erdos552.equitable_refine_variance
#print axioms Erdos552.equitable_refine_variance_gap
#print axioms Erdos552.equitable_refine_energy_scalar
#print axioms Erdos552.equitable_refine_nonconstant_edge
#print axioms Erdos552.equitable_refine_t28_block
#print axioms Erdos552.equitable_refine_t28_profiles
#print axioms Erdos552.equitable_refine_five_classes
