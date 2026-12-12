import Mathlib

open scoped BigOperators

namespace Erdos552

/-- The chord of the absolute-value function across consecutive integers
is a lower bound on all integer arguments. -/
theorem shifted_leave_integer_chord (k : ℤ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t+(1-2*t)*(k:ℝ) ≤ |(k:ℝ)-t| := by
  by_cases hk : k ≤ 0
  · have hk' : (k:ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonpos (by linarith : (k:ℝ)-t ≤ 0)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (neg_nonneg.mpr hk')]
  · have hk1 : (1:ℤ) ≤ k := by omega
    have hk' : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk1
    rw [abs_of_nonneg (by linarith : 0 ≤ (k:ℝ)-t)]
    nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr hk')]

/-- Integral degree surplus has a uniform absolute dispersion at a
half-integral band, even with arbitrary nonnegative normalized weights. -/
theorem shifted_leave_half_band_weighted {ι : Type*} (S : Finset ι)
    (k : ι → ℤ) (w : ι → ℝ) (p : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hs : (∑ i ∈ S, w i) = 1)
    (hp : (∑ i ∈ S, w i*(k i:ℝ)) = p) :
    3/8 ≤ ∑ i ∈ S, w i*|(k i:ℝ)+p-1/2| := by
  let E : ℝ := ∑ i ∈ S, w i*|(k i:ℝ)+p-1/2|
  change 3/8 ≤ E
  have hmean : (∑ i ∈ S, w i*((k i:ℝ)+p-1/2)) = 2*p-1/2 := by
    calc
      _ = (∑ i ∈ S, w i*(k i:ℝ)) + (∑ i ∈ S, w i)*(p-1/2) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [hp,hs]; ring
  have h1 : 2*p-1/2 ≤ E := by
    rw [← hmean]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (le_abs_self _) (hw i hi)
  have h2 : 1/2-2*p ≤ E := by
    have hn : -(∑ i ∈ S, w i*((k i:ℝ)+p-1/2)) ≤ E := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i hi => by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hw i hi)
    linarith only [hn,hmean]
  by_cases h0 : 0 ≤ p
  · by_cases hh : p ≤ 1/2
    · have hc : (∑ i ∈ S, w i*((1/2-p)+(1-2*(1/2-p))*(k i:ℝ))) ≤ E := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        rw [show (k i:ℝ)+p-1/2 = (k i:ℝ)-(1/2-p) by ring]
        exact shifted_leave_integer_chord (k i) (1/2-p) (by linarith) (by linarith)
      have he : (∑ i ∈ S, w i*((1/2-p)+(1-2*(1/2-p))*(k i:ℝ))) =
          (1/2-p)+(1-2*(1/2-p))*p := by
        calc
          _ = (1/2-p)*(∑ i ∈ S, w i) + (1-2*(1/2-p))*(∑ i ∈ S, w i*(k i:ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
          _ = _ := by rw [hs,hp]; ring
      rw [he] at hc
      nlinarith only [hc,sq_nonneg (p-1/4)]
    · linarith only [h1,hh]
  · linarith only [h2,h0]

/-- Scalar cost of a nonexceptional eigenvalue. -/
theorem shifted_leave_rank_cost (s a l : ℝ)
    (ha : 0 ≤ a) (has : a ≤ s) (hl : -s ≤ l) (hla : l ≤ a) :
    |l*(l-a)| ≤ s*(a-l) := by
  have hx : 0 ≤ a-l := sub_nonneg.mpr hla
  rw [show l*(l-a) = (-l)*(a-l) by ring, abs_mul, abs_neg, abs_of_nonneg hx]
  have hb : |l| ≤ s := abs_le.mpr ⟨hl,le_trans hla has⟩
  exact mul_le_mul_of_nonneg_right hb hx

/-- Allow the unique eigenvalue above the compression bound. -/
theorem shifted_leave_rank_top (s a l : ℝ)
    (ha : 0 ≤ a) (has : a ≤ s) (hal : a ≤ l) (hl : l ≤ s) :
    |l*(l-a)| ≤ s*(a-l)+2*s*(s-a) := by
  rw [abs_of_nonneg (mul_nonneg (le_trans ha hal) (sub_nonneg.mpr hal))]
  have h : (l+s)*(l-a) ≤ (2*s)*(s-a) :=
    mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hal) (by linarith)
  nlinarith only [h]

/-- The absolute diagonal is bounded by the spectral absolute sum,
using just the nonnegative squared coordinates of the spectral basis. -/
theorem shifted_leave_diagonal_absolute {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (w : ι → κ → ℝ) (z : κ → ℝ)
    (hw : ∀ i ∈ I, ∀ j ∈ K, 0 ≤ w i j)
    (hcol : ∀ j ∈ K, (∑ i ∈ I, w i j) = 1) :
    (∑ i ∈ I, |∑ j ∈ K, w i j*z j|) ≤ ∑ j ∈ K, |z j| := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ K, w i j*|z j| := by
      apply Finset.sum_le_sum
      intro i hi
      apply abs_le.mpr
      constructor
      · have ht := Finset.sum_le_sum (s:=K) (fun j hj =>
            mul_le_mul_of_nonneg_left (show -|z j| ≤ z j by linarith [neg_le_abs (z j)]) (hw i hi j hj))
        simpa only [mul_neg, Finset.sum_neg_distrib] using ht
      · exact Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (le_abs_self (z j)) (hw i hi j hj)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_mul, hcol j hj, one_mul]

/-- Sum the spectral cost over the nonzero eigenvalues below the bound. -/
theorem shifted_leave_spectral_sum {ι : Type*} (I : Finset ι) (l : ι → ℝ)
    (a s : ℝ) (ha : 0 ≤ a) (has : a ≤ s)
    (hneg : ∀ i ∈ I, -s ≤ l i) (hpos : ∀ i ∈ I, l i ≤ a) :
    (∑ i ∈ I, |l i*(l i-a)|) ≤ s*(a*(I.card:ℝ)-∑ i ∈ I, l i) := by
  calc
    _ ≤ ∑ i ∈ I, s*(a-l i) :=
      Finset.sum_le_sum fun i hi => shifted_leave_rank_cost s a (l i) ha has (hneg i hi) (hpos i hi)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [nsmul_eq_mul, mul_comm]

/-- Add the single possible exceptional eigenvalue to the rank budget. -/
theorem shifted_leave_one_top_budget {ι : Type*} (I : Finset ι) (l : ι → ℝ)
    (a s top : ℝ) (ha : 0 ≤ a) (has : a ≤ s)
    (hneg : ∀ i ∈ I, -s ≤ l i) (hpos : ∀ i ∈ I, l i ≤ a)
    (htop : a ≤ top) (hts : top ≤ s) :
    (∑ i ∈ I, |l i*(l i-a)|)+|top*(top-a)| ≤
      s*(a*((I.card:ℝ)+1)-((∑ i ∈ I, l i)+top))+2*s*(s-a) := by
  have h1 := shifted_leave_spectral_sum I l a s ha has hneg hpos
  have h2 := shifted_leave_rank_top s a top ha has htop hts
  nlinarith only [h1,h2]

end Erdos552

#print axioms Erdos552.shifted_leave_integer_chord
#print axioms Erdos552.shifted_leave_half_band_weighted
#print axioms Erdos552.shifted_leave_rank_cost
#print axioms Erdos552.shifted_leave_rank_top
#print axioms Erdos552.shifted_leave_diagonal_absolute
#print axioms Erdos552.shifted_leave_spectral_sum
#print axioms Erdos552.shifted_leave_one_top_budget
