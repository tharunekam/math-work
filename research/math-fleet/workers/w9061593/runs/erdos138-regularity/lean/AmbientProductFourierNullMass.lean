import AmbientFiniteFourierObstruction

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- The exact weights of all known constant terms may be pooled, even
when a single frequency value has many different original word labels. -/
theorem ambient_finite_fourier_obstruction_on_null_set {ι : Type*} [Fintype ι]
    (W : ι → ℝ) (G : ι → ℂ) (K : Finset ι) {σ : ℝ}
    (sp : 0<σ) (positive : ∀ i, 0≤W i) (mass : ∑ i, W i=1)
    (atom : σ≤∑ i ∈ K, W i) (trivial : ∀ i ∈ K, G i=1)
    (small : (∑ i, W i*(G i).re)≤σ/4) :
    ∃ i, i ∉ K ∧ σ/2≤‖G i‖ := by
  classical
  by_contra missing
  have lower (i : ι) : (if i ∈ K then W i else 0)-W i*(σ/2)≤W i*(G i).re := by
    by_cases old : i ∈ K
    · rw [if_pos old,trivial i old,Complex.one_re,mul_one]
      exact sub_le_self _ (mul_nonneg (positive _) (by positivity))
    · rw [if_neg old,zero_sub]
      have no : ‖G i‖<σ/2 := lt_of_not_ge (fun h => missing ⟨i,old,h⟩)
      have bound : -(G i).re≤‖G i‖ := by simpa using Complex.re_le_norm (-G i)
      have real : -(σ/2)≤(G i).re := by linarith only [no,bound]
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left real (positive i)
  have total := sum_le_sum (s:=univ) (fun i _ => lower i)
  rw [sum_sub_distrib,←sum_mul,mass,one_mul] at total
  have peak : (∑ i, if i ∈ K then W i else 0)=∑ i ∈ K, W i := by
    rw [←sum_filter]
    simp
  rw [peak] at total
  linarith only [total,small,sp,atom]

/-- Product words in the entire ambient coordinate list form a single
probability distribution. The diagonal pair of words has at least the
dth power of the one-dimensional squared weight mass. -/
theorem ambient_product_word_weights (d W : ℕ) (π : Fin W → ℝ)
    (pos : ∀ j, 0≤π j) (mass : ∑ j, π j=1) :
    let w := fun a : Fin d → Fin W => ∏ i, π (a i)
    (∀ a, 0≤w a) ∧ (∑ a, w a)=1 ∧ (∑ a, (w a)^2)=(∑ j, (π j)^2)^d ∧
      (∑ z : (Fin d → Fin W) × (Fin d → Fin W), w z.1*w z.2)=1 := by
  classical
  intro w
  have good : (∑ a, w a)=1 := by
    change (∑ a : Fin d → Fin W, ∏ i, π (a i))=1
    rw [← Fintype.prod_sum (fun (_ : Fin d) (i : Fin W) => π i)]
    simp only [mass,prod_const_one]
  refine ⟨fun a => prod_nonneg (fun i _ => pos (a i)),good,?_,?_⟩
  · change (∑ a : Fin d → Fin W, (∏ i, π (a i))^2)=_
    have expanded (a : Fin d → Fin W) : (∏ i, π (a i))^2=∏ i, (π (a i))^2 :=
      (Finset.prod_pow univ 2 (fun i => π (a i))).symm
    simp_rw [expanded]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (i : Fin W) => (π i)^2)]
    simp only [prod_const,card_univ,Fintype.card_fin]
  · rw [Fintype.sum_prod_type]
    simp only [←mul_sum,good,mul_one]

end E138Regularity.Higher
