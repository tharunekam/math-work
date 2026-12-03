import Mathlib

/-!
# Euclidean distance degree for Möbius alignment

Source: https://arxiv.org/html/2402.00648, Conjecture 7.6(1).

For generic real input and target coordinates, count the complex critical
Möbius transformations of the sum of squared residuals. Matrices are
normalized by scaling their first nonzero coefficient to one. The critical
equations differentiate the rational evaluation in every matrix direction;
the scaling direction already has derivative zero.
-/

namespace OMA.S_arxiv_2402_00648

open scoped BigOperators

def IsCritical {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  let numerator := fun i => m 0 * (X i : ℂ) + m 1
  let denominator := fun i => m 2 * (X i : ℂ) + m 3
  (∃ j, m j = 1 ∧ ∀ k < j, m k = 0) ∧
    m 0 * m 3 ≠ m 1 * m 2 ∧
    (∀ i, denominator i ≠ 0) ∧
    ∀ v : Fin 4 → ℂ,
      ∑ i : Fin n, (numerator i / denominator i - (y i : ℂ)) *
        (((v 0 * (X i : ℂ) + v 1) * denominator i -
          numerator i * (v 2 * (X i : ℂ) + v 3)) / denominator i ^ 2) = 0

open scoped BigOperators

def coordNormalized (m : Fin 4 → ℂ) : Prop :=
  ∃ j, m j = 1 ∧ ∀ k < j, m k = 0

def coordDirectional {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  ∀ v : Fin 4 → ℂ,
    ∑ i, ((m 0 * (X i : ℂ) + m 1) / (m 2 * (X i : ℂ) + m 3) - y i) *
      (((v 0 * (X i : ℂ) + v 1) * (m 2 * (X i : ℂ) + m 3) -
        (m 0 * (X i : ℂ) + m 1) * (v 2 * (X i : ℂ) + v 3)) /
        (m 2 * (X i : ℂ) + m 3) ^ 2) = 0

def coordRegular {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) : Prop :=
  m 0 * m 3 ≠ m 1 * m 2 ∧ (∀ i, m 2 * (X i : ℂ) + m 3 ≠ 0) ∧ coordDirectional X y m

theorem coord_critical_iff {n : ℕ} (X y : Fin n → ℝ) (m : Fin 4 → ℂ) :
    IsCritical X y m ↔ coordNormalized m ∧ coordRegular X y m := Iff.rfl

def coordScale (k : ℂ) (m : Fin 4 → ℂ) (i : Fin 4) := k * m i

theorem coord_direction_scale {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ} {k : ℂ}
    (hk : k ≠ 0) (hmen : ∀ i, m 2 * (X i : ℂ) + m 3 ≠ 0)
    (h : coordDirectional X y m) : coordDirectional X y (coordScale k m) := by
  intro v
  convert h (coordScale k⁻¹ v) using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold coordScale
  have hden : k * m 2 * (X i : ℂ) + k * m 3 ≠ 0 := by
    rw [mul_assoc, ← mul_add]
    exact mul_ne_zero hk (hmen i)
  field_simp [hk, hden, hmen i]

theorem coord_regular_scale {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ} {k : ℂ}
    (hk : k ≠ 0) (h : coordRegular X y m) : coordRegular X y (coordScale k m) := by
  obtain ⟨hd, hm, hv⟩ := h
  refine ⟨?_, ?_, coord_direction_scale hk hm hv⟩
  · unfold coordScale
    intro he
    apply hd
    apply mul_left_cancel₀ (mul_ne_zero hk hk)
    linear_combination he
  · intro i
    unfold coordScale
    rw [mul_assoc, ← mul_add]
    exact mul_ne_zero hk (hm i)

def coordNormalize (m : Fin 4 → ℂ) : Fin 4 → ℂ :=
  coordScale (if m 0 = 0 then (m 1)⁻¹ else (m 0)⁻¹) m

theorem coord_normalize_factor_ne {m : Fin 4 → ℂ} (h : m 0 * m 3 ≠ m 1 * m 2) :
    (if m 0 = 0 then (m 1)⁻¹ else (m 0)⁻¹) ≠ 0 := by
  split <;> rename_i hz
  · apply inv_ne_zero
    intro hz'
    simp [hz, hz'] at h
  · exact inv_ne_zero hz

theorem coord_normalize_normalized {m : Fin 4 → ℂ} (h : m 0 * m 3 ≠ m 1 * m 2) :
    coordNormalized (coordNormalize m) := by
  by_cases h0 : m 0 = 0
  · have h1 : m 1 ≠ 0 := by intro he; simp [h0, he] at h
    refine ⟨1, by simp [coordNormalize, coordScale, h0, h1], ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    simp [hi0, coordNormalize, coordScale, h0]
  · exact ⟨0, by simp [coordNormalize, coordScale, h0], by intro i hi; omega⟩

theorem coord_normalize_critical {n : ℕ} {X y : Fin n → ℝ} {m : Fin 4 → ℂ}
    (h : coordRegular X y m) : IsCritical X y (coordNormalize m) :=
  ⟨coord_normalize_normalized h.1, coord_regular_scale (coord_normalize_factor_ne h.1) h⟩

theorem coord_normalize_scale {m : Fin 4 → ℂ} {k : ℂ} (hk : k ≠ 0) :
    coordNormalize (coordScale k m) = coordNormalize m := by
  funext i
  by_cases h0 : m 0 = 0
  · simp [coordNormalize, coordScale, h0, hk, mul_assoc, mul_left_comm, mul_comm]
  · simp [coordNormalize, coordScale, h0, hk, mul_assoc, mul_left_comm, mul_comm]

theorem coord_normalize_fixed {m : Fin 4 → ℂ} (hd : m 0 * m 3 ≠ m 1 * m 2)
    (hn : coordNormalized m) : coordNormalize m = m := by
  obtain ⟨j, hj, he⟩ := hn
  have hj' : j = 0 ∨ j = 1 := by
    by_contra! hp
    have z := he 0 (by omega)
    have o := he 1 (by omega)
    simp [z, o] at hd
  rcases hj' with rfl | rfl
  · funext i
    simp [coordNormalize, coordScale, hj]
  · have h0 := he 0 (by decide)
    funext i
    simp [coordNormalize, coordScale, h0, hj]

theorem coord_moments {n : ℕ} (r u w : Fin n → ℂ) :
    (∀ A B C : ℂ, ∑ i, r i * (A + B * u i + C * w i) = 0) ↔
      (∑ i, r i = 0) ∧ (∑ i, r i * u i = 0) ∧ (∑ i, r i * w i = 0) := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 0 0, by simpa using h 0 1 0, by simpa using h 0 0 1⟩
  · rintro ⟨hr, hu, hw⟩ A B C
    calc
      _ = ∑ i, (A * r i + B * (r i * u i) + C * (r i * w i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hr, hu, hw]

def coordFiniteMatrix (t a b : ℂ) : Fin 4 → ℂ := ![a, b - a * t, 1, -t]
def coordAffineMatrix (a b : ℂ) : Fin 4 → ℂ := ![b, a, 0, 1]

def coordFiniteEquations {n : ℕ} (X y : Fin n → ℝ) (t a b : ℂ) : Prop :=
  let u := fun i => ((X i : ℂ) - t)⁻¹
  let r := fun i => a + b * u i - (y i : ℂ)
  b ≠ 0 ∧ (∀ i, (X i : ℂ) ≠ t) ∧
    (∑ i, r i = 0) ∧ (∑ i, r i * u i = 0) ∧ (∑ i, r i * u i ^ 2 = 0)

def coordAffineEquations {n : ℕ} (X y : Fin n → ℝ) (a b : ℂ) : Prop :=
  let r := fun i => a + b * (X i : ℂ) - (y i : ℂ)
  b ≠ 0 ∧ (∑ i, r i = 0) ∧ (∑ i, r i * (X i : ℂ) = 0) ∧ (∑ i, r i * (X i : ℂ)^2 = 0)

private theorem coord_finite_value (x t a b : ℂ) (h : x ≠ t) :
    (a*x + (b-a*t)) / (x-t) = a+b*(x-t)⁻¹ := by
  field_simp [sub_ne_zero.mpr h]
  <;> ring

private theorem coord_finite_variation (x t a b : ℂ) (v : Fin 4 → ℂ) (h : x ≠ t) :
    ((v 0*x+v 1)*(x-t)-(a*x+(b-a*t))*(v 2*x+v 3))/(x-t)^2 =
      (v 0-a*v 2) +
      (v 0*t+v 1-a*(v 2*t+v 3)-b*v 2)*(x-t)⁻¹ +
      (-b*(v 2*t+v 3))*((x-t)⁻¹)^2 := by
  field_simp [sub_ne_zero.mpr h]
  <;> ring

theorem coord_finite_regular_iff {n : ℕ} (X y : Fin n → ℝ) (t a b : ℂ) :
    coordRegular X y (coordFiniteMatrix t a b) ↔ coordFiniteEquations X y t a b := by
  let u : Fin n → ℂ := fun i => ((X i : ℂ)-t)⁻¹
  let r : Fin n → ℂ := fun i => a+b*u i-(y i : ℂ)
  have hreg : coordRegular X y (coordFiniteMatrix t a b) ↔
      b ≠ 0 ∧ (∀ i, (X i : ℂ) ≠ t) ∧ coordDirectional X y (coordFiniteMatrix t a b) := by
    unfold coordRegular
    simp only [coordFiniteMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, one_mul, mul_one]
    have hdet : a * -t ≠ b - a * t ↔ b ≠ 0 := by
      constructor <;> intro h h' <;> apply h <;> linear_combination h'
    rw [hdet]
    simp only [← sub_eq_add_neg, sub_ne_zero]
  rw [hreg]
  change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ (∑ i, r i = 0) ∧ (∑ i, r i*u i = 0) ∧
    ∑ i, r i*(u i)^2 = 0
  rw [← coord_moments r u (fun i => (u i)^2)]
  apply and_congr_right
  intro hb
  apply and_congr_right
  intro hp
  have equ (v : Fin 4 → ℂ) :
      (∑ i, ((a*(X i : ℂ)+(b-a*t))/((X i : ℂ)-t)-(y i : ℂ)) *
        (((v 0*(X i : ℂ)+v 1)*((X i : ℂ)-t) -
          (a*(X i : ℂ)+(b-a*t))*(v 2*(X i : ℂ)+v 3)) / ((X i : ℂ)-t)^2)) =
      ∑ i, r i * ((v 0-a*v 2) +
        (v 0*t+v 1-a*(v 2*t+v 3)-b*v 2)*u i +
        (-b*(v 2*t+v 3))*(u i)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_finite_value _ _ _ _ (hp i), coord_finite_variation _ _ _ _ v (hp i)]
  unfold coordDirectional
  simp only [coordFiniteMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, one_mul, ← sub_eq_add_neg]
  constructor
  · intro h A B C
    specialize h ![A, B-A*t-a*C/b, 0, -C/b]
    rw [equ] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, zero_mul, mul_zero, zero_add, sub_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hb]
    <;> ring
  · intro h v
    rw [equ]
    apply h

private theorem coord_affine_variation (x a b : ℂ) (v : Fin 4 → ℂ) :
    v 0*x+v 1-(b*x+a)*(v 2*x+v 3) =
      (v 1-a*v 3)+(v 0-b*v 3-a*v 2)*x+(-b*v 2)*x^2 := by ring

theorem coord_affine_regular_iff {n : ℕ} (X y : Fin n → ℝ) (a b : ℂ) :
    coordRegular X y (coordAffineMatrix a b) ↔ coordAffineEquations X y a b := by
  let r : Fin n → ℂ := fun i => a+b*(X i : ℂ)-(y i : ℂ)
  change _ ↔ b ≠ 0 ∧ (∑ i, r i = 0) ∧ (∑ i, r i * (X i : ℂ) = 0) ∧
    ∑ i, r i * (X i : ℂ)^2 = 0
  rw [← coord_moments r (fun i => (X i : ℂ)) (fun i => (X i : ℂ)^2)]
  unfold coordRegular coordDirectional
  simp only [coordAffineMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, zero_mul, zero_add, mul_zero, mul_one,
    one_pow, div_one, one_ne_zero, implies_true, true_and]
  apply and_congr_right
  intro hb
  have he (v : Fin 4 → ℂ) :
      (∑ i, (b*(X i : ℂ)+a-y i) * (v 0*(X i : ℂ)+v 1 -
        (b*(X i : ℂ)+a)*(v 2*(X i : ℂ)+v 3))) =
      ∑ i, r i * ((v 1-a*v 3)+(v 0-b*v 3-a*v 2)*(X i : ℂ)+(-b*v 2)*(X i : ℂ)^2) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_affine_variation, add_comm (b * _) a]
  constructor
  · intro h A B C
    specialize h ![B-a*C/b,A,-C/b,0]
    rw [he] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, mul_zero, sub_zero] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hb]
    <;> ring
  · intro h v
    rw [he]
    apply h
end OMA.S_arxiv_2402_00648
