import Mathlib

namespace Erdos552

theorem signed_energy_support
    {ι : Type*} (s t : Finset ι) (ht : t ⊆ s) (x : ι → ℝ) :
    (∑ i ∈ t, x i)^2 ≤ (t.card : ℝ) * (∑ i ∈ s, (x i)^2) := by
  have hc : (∑ i ∈ t, x i)^2 ≤ (t.card : ℝ) * (∑ i ∈ t, (x i)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1 : ℝ)) x
  have hs : (∑ i ∈ t, (x i)^2) ≤ ∑ i ∈ s, (x i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => sq_nonneg (x i))
  exact hc.trans (mul_le_mul_of_nonneg_left hs (by positivity))

theorem signed_energy_weighted_ledger
    {ι : Type*} (s : Finset ι) (b u : ι → ℝ) (d : ℝ)
    (h : ∀ i ∈ s, b i ^ 2 = 4*d+1+4*u i) :
    (∑ i ∈ s, (b i * u i)^2) =
      (4*d+1)*(∑ i ∈ s, (u i)^2) + 4*(∑ i ∈ s, (u i)^3) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (b i * u i)^2 = b i ^ 2 * u i ^ 2 := by ring
    _ = (4*d+1)*(u i)^2 + 4*(u i)^3 := by rw [h i hi]; ring

theorem signed_energy_centered_trace
    (n d h tau : ℝ) (hn : n = d^2+h) :
    2*tau+2*n*d-(2*d+1)*d^2 = 2*tau+d*(2*h-d) := by
  rw [hn]
  ring

theorem signed_energy_regular_square
    (n d h k tau : ℝ) (hn : n = d^2+h) (hk : k = n-1-d*(d-1)) :
    n*(k-d)+2*tau+n-h^2 = h*d^2+2*tau := by
  rw [hk, hn]
  ring

theorem signed_energy_regular_cube
    (n d h k tau H Z : ℝ) (hn : n = d^2+h) (hk : k = n-1-d*(d-1)) :
    tau+3*H-Z-3*(n*(k-d)+2*tau)-n+h^3 =
      3*H-Z-5*tau-3*n*h+2*n+h^3 := by
  rw [hk, hn]
  ring

theorem signed_energy_finite_cap
    (n d tau H Z E : ℝ)
    (hd : 10000 ≤ d) (hn : n = d^2+d/2)
    (ht : 0 ≤ tau) (ht' : tau ≤ n*d) (hZ : 0 ≤ Z)
    (hH : H ≤ n*(3*d/2)*(1+d/80))
    (hE : E = (4*d+1)*(d^3/2+2*tau) +
      4*(3*H-Z-5*tau-3*n*(d/2)+2*n+(d/2)^3)) :
    E ≤ (56/25)*n*d^2+8*d*tau := by
  have hd0 : 0 ≤ d := by linarith
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have hnd : 0 ≤ n*d := mul_nonneg hn0 hd0
  have hnd2 : d^2 ≤ n := by linarith
  have hd3 : d^3 ≤ n*d := by
    nlinarith [mul_le_mul_of_nonneg_right hnd2 hd0]
  have hmain : (4*d+1)*(d^3/2+2*tau) ≤ (4*d+1)*(n*d/2+2*tau) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h8 : 8*n ≤ n*d := by
    nlinarith [mul_le_mul_of_nonneg_left (show 8 ≤ d by linarith) hn0]
  have hbudget : 22*(n*d) ≤ (3/200)*n*d^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 22 ≤ (3/200)*d by linarith) hnd]
  nlinarith [sq_nonneg d]

theorem signed_energy_threshold_gap
    (n d tau : ℝ) (hn : 0 ≤ n) (hd : 0 ≤ d) (ht : n*d/2 ≤ tau) :
    (4*n/25)*((56/25)*n*d^2+8*d*tau) ≤ (2*tau)^2 := by
  have hz : 0 ≤ tau-n*d/2 := by linarith
  have hgap : 0 ≤ 4*(tau-n*d/2)^2 +
      (68/25)*(n*d)*(tau-n*d/2) + (1/625)*(n*d)^2 := by positivity
  nlinarith

theorem signed_energy_finite_dimension
    (n d tau E S : ℝ) (hn : 0 < n) (hd : 0 < d)
    (ht : n*d/2 ≤ tau) (hS : 0 ≤ S)
    (hE : E ≤ (56/25)*n*d^2+8*d*tau)
    (hcs : (2*tau)^2 ≤ S*E) :
    4*n/25 ≤ S := by
  have ht0 : 0 < tau := lt_of_lt_of_le (by positivity) ht
  have hp : 0 < (56/25)*n*d^2+8*d*tau := by positivity
  by_contra! h
  have hprod := mul_le_mul_of_nonneg_left hE hS
  have hstrict := mul_lt_mul_of_pos_right h hp
  have hgap := signed_energy_threshold_gap n d tau hn.le hd.le ht
  linarith

end Erdos552

#print axioms Erdos552.signed_energy_support
#print axioms Erdos552.signed_energy_weighted_ledger
#print axioms Erdos552.signed_energy_centered_trace
#print axioms Erdos552.signed_energy_regular_square
#print axioms Erdos552.signed_energy_regular_cube
#print axioms Erdos552.signed_energy_finite_cap
#print axioms Erdos552.signed_energy_threshold_gap
#print axioms Erdos552.signed_energy_finite_dimension
