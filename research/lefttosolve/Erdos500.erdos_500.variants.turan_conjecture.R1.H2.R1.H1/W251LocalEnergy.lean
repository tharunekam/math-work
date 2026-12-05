import W251Quadratic

/-! # Conditional flag products and the edge-density inequality

All means are over finite uniform spaces. The two vertices extending the same
root are sampled independently. This makes each expected matrix product equal
to the quadratic form evaluated on the vector of conditional means.
-/

noncomputable section

namespace W251LocalEnergy

open scoped BigOperators

def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

private theorem mean_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem mean_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

private theorem mean_mul_right {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    mean (fun x => f x * c) = mean f * c := by
  unfold mean
  rw [← Finset.sum_mul]
  ring

/-- A matrix expression with independently sampled left and right arguments. -/
def bilinear {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * x i * y j

theorem mean_bilinear {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    (M : ι → ι → ℝ) (x : α → ι → ℝ) (y : β → ι → ℝ) :
    mean (fun a => mean (fun b => bilinear M (x a) (y b))) =
      bilinear M (fun i => mean (fun a => x a i)) (fun j => mean (fun b => y b j)) := by
  unfold bilinear
  simp only [mean_sum, mean_mul_left, mean_mul_right]

def firstMatrix : Fin 4 → Fin 4 → ℝ :=
  ![![32,-4,-22,25], ![-4,16,1,-13], ![-22,1,17,-17], ![25,-13,-17,27]]

def secondMatrix : Fin 5 → Fin 5 → ℝ :=
  ![![64,-20,6,-42,44], ![-20,40,25,-41,-19], ![6,25,28,-55,-1],
    ![-42,-41,-55,131,-18], ![44,-19,-1,-18,33]]

theorem firstMatrix_eq (x : Fin 4 → ℝ) :
    bilinear firstMatrix x x / 24 = W251Quadratic.firstForm (x 0) (x 1) (x 2) (x 3) := by
  simp [bilinear, firstMatrix, W251Quadratic.firstForm, Fin.sum_univ_succ]
  ring

theorem secondMatrix_eq (x : Fin 5 → ℝ) :
    bilinear secondMatrix x x / 24 =
      W251Quadratic.secondForm (x 0) (x 1) (x 2) (x 3) (x 4) := by
  simp [bilinear, secondMatrix, W251Quadratic.secondForm, Fin.sum_univ_succ]
  ring

theorem first_flag_product_nonneg {α : Type*} [Fintype α] (x : α → Fin 4 → ℝ) :
    0 ≤ mean (fun a => mean (fun b => bilinear firstMatrix (x a) (x b))) / 24 := by
  rw [mean_bilinear, firstMatrix_eq]
  exact W251Quadratic.firstForm_nonneg _ _ _ _

theorem second_flag_product_nonneg {α : Type*} [Fintype α] (x : α → Fin 5 → ℝ) :
    0 ≤ mean (fun a => mean (fun b => bilinear secondMatrix (x a) (x b))) / 24 := by
  rw [mean_bilinear, secondMatrix_eq]
  exact W251Quadratic.secondForm_nonneg _ _ _ _ _

theorem edge_product_upper {α : Type*} [Fintype α] [Nonempty α] (e : α → ℝ) :
    mean (fun v => (e v - 4 / 9) * (1 - e v)) ≤ (5 / 9) * (mean e - 4 / 9) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (∑ v, (e v - 4 / 9) * (1 - e v)) ≤ ∑ v, (5 / 9) * (e v - 4 / 9) :=
    Finset.sum_le_sum fun v _ => by nlinarith only [sq_nonneg (e v - 4 / 9)]
  unfold mean
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ _ := h
    _ = _ := by
      field_simp [hcard.ne']
      ring

/-- An additive error for the certificate transfers to the global edge density. -/
theorem density_of_certificate_error {α : Type*} [Fintype α] [Nonempty α]
    (e : α → ℝ) (err flag : ℝ) (hflag : 0 ≤ flag)
    (hcert : -err ≤ mean (fun v => (e v - 4 / 9) * (1 - e v)) - flag) :
    4 / 9 ≤ mean e + 9 / 5 * err := by
  linarith only [edge_product_upper e, hflag, hcert]

end W251LocalEnergy
