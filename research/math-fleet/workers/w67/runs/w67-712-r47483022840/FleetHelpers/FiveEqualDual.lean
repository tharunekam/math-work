import FleetHelpers.OneTypeOrder

namespace FleetHelpers.FiveEqualDual

open scoped BigOperators

theorem price_exchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (w : ℝ) (edge : ι → κ → ℝ) :
    (∑ i, p i*(w*(∑ j, q j*edge i j))) =
      w*(∑ j, q j*(∑ i, p i*edge i j)) := by
  calc
    _ = ∑ i, ∑ j, p i*(w*(q j*edge i j)) := by simp only [Finset.mul_sum]
    _ = ∑ j, ∑ i, p i*(w*(q j*edge i j)) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro i _
      ring

theorem price_assembly {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p rowCost : ι → ℝ) (q : κ → ℝ) (edge : ι → κ → ℝ) (w mu : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hw : 0 ≤ w)
    (hmu : mu ≤ mu*(∑ i, p i))
    (hrow : ∀ i, mu+w*(∑ j, q j*edge i j) ≤ rowCost i) :
    mu+w*(∑ j, q j-(q j)^2/12) ≤
      (∑ i, p i*rowCost i)+w*(∑ j, 3*(max (1-(∑ i, p i*edge i j)) 0)^2) := by
  have ha := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hp i))
  simp only [mul_add,Finset.sum_add_distrib] at ha
  rw [← Finset.sum_mul,price_exchange] at ha
  have hb := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => OneTypeOrder.pointwise_variance (q j) (∑ i, p i*edge i j) (hq j))
  simp only [Finset.sum_add_distrib] at hb
  have H := mul_le_mul_of_nonneg_left hb hw
  nlinarith only [ha,H,hmu]

end FleetHelpers.FiveEqualDual
