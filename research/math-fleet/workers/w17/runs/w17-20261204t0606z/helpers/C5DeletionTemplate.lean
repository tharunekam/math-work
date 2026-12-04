import Mathlib

namespace MathFleetC5Deletion
noncomputable section
open scoped BigOperators

abbrev C := Fin 5

def cycAdj (i j : C) : Prop := j = i + 1 ∨ i = j + 1
instance : DecidableRel cycAdj := fun i j => by unfold cycAdj; infer_instance

theorem sum_fin5 (f : C → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset C) = {0, 1, 2, 3, 4} := by decide
  norm_num [hu, Fin.ext_iff] <;> ring

def pivot (i : C) (b : Bool) : C := if b then i + 4 else i + 3

def coeff (λ : C → Bool → ℝ) (i : C) (b : Bool) (j : C) : ℝ :=
  if j = i ∨ j = i + 2 then 1 else if j = pivot i b then λ i b else 0

def mean10 (f : C → Bool → ℝ) : ℝ :=
  (∑ i, (f i false + f i true)) / 10

def pairMean (λ : C → Bool → ℝ) (x y : C) : ℝ :=
  mean10 (fun i b => coeff λ i b x * coeff λ i b y)

def residual (X : C → ℝ) (i : C) : ℝ := 1/2 - X i - X (i+2)

def fraction (X : C → ℝ) (i : C) (b : Bool) : ℝ :=
  residual X i / X (pivot i b)

def classCost (λ : C → Bool → ℝ) (E : C → C → ℝ) (i : C) (b : Bool) : ℝ :=
  ∑ x, ∑ y, coeff λ i b x * coeff λ i b y * E x y

def template (X : C → ℝ) (x y : C) : ℝ :=
  if cycAdj x y then X x * X y else 0

def missing (X : C → ℝ) (E : C → C → ℝ) : ℝ :=
  ∑ x, ∑ y, if cycAdj x y then X x * X y - E x y else 0

def illegal (E : C → C → ℝ) : ℝ :=
  ∑ x, ∑ y, if cycAdj x y then 0 else E x y

theorem coeff_bounds (λ : C → Bool → ℝ)
    (hλ : ∀ i b, 1/3 ≤ λ i b ∧ λ i b ≤ 4/5) (i j : C) (b : Bool) :
    0 ≤ coeff λ i b j ∧ coeff λ i b j ≤ 1 := by
  have h := hλ i b
  unfold coeff
  split_ifs <;> constructor <;> linarith

theorem pairMean_legal (λ : C → Bool → ℝ)
    (hλ : ∀ i b, 1/3 ≤ λ i b ∧ λ i b ≤ 4/5)
    (x y : C) (h : cycAdj x y) : 1/15 ≤ pairMean λ x y := by
  have h0f := hλ 0 false
  have h0t := hλ 0 true
  have h1f := hλ 1 false
  have h1t := hλ 1 true
  have h2f := hλ 2 false
  have h2t := hλ 2 true
  have h3f := hλ 3 false
  have h3t := hλ 3 true
  have h4f := hλ 4 false
  have h4t := hλ 4 true
  fin_cases x <;> fin_cases y <;>
    norm_num [cycAdj, pairMean, mean10, sum_fin5, coeff, pivot] at h ⊢ <;>
    linarith only [h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, h4f, h4t]

theorem pairMean_illegal (λ : C → Bool → ℝ)
    (hλ : ∀ i b, 1/3 ≤ λ i b ∧ λ i b ≤ 4/5)
    (x y : C) (h : ¬ cycAdj x y) : pairMean λ x y ≤ 3/5 := by
  have h0f := hλ 0 false
  have h0t := hλ 0 true
  have h1f := hλ 1 false
  have h1t := hλ 1 true
  have h2f := hλ 2 false
  have h2t := hλ 2 true
  have h3f := hλ 3 false
  have h3t := hλ 3 true
  have h4f := hλ 4 false
  have h4t := hλ 4 true
  fin_cases x <;> fin_cases y <;>
    norm_num [cycAdj, pairMean, mean10, sum_fin5, coeff, pivot] at h ⊢ <;>
    nlinarith only [h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, h4f, h4t]

theorem mean10_sum {T : Type*} [Fintype T] (f : T → C → Bool → ℝ) :
    mean10 (fun i b => ∑ t, f t i b) = ∑ t, mean10 (f t) := by
  simp only [mean10, Finset.sum_add_distrib, add_div, Finset.sum_div]
  apply congrArg₂ (fun x y : ℝ => x+y) <;> exact Finset.sum_comm

theorem mean10_mul (f : C → Bool → ℝ) (a : ℝ) :
    mean10 (fun i b => f i b * a) = mean10 f * a := by
  simp only [mean10, ← add_mul, ← Finset.sum_mul]
  ring

theorem mean_classCost (λ : C → Bool → ℝ) (E : C → C → ℝ) :
    mean10 (classCost λ E) = ∑ x, ∑ y, pairMean λ x y * E x y := by
  unfold classCost
  rw [mean10_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mean10_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact mean10_mul (fun i b => coeff λ i b x * coeff λ i b y) (E x y)

theorem fraction_bounds (X : C → ℝ)
    (hX : ∀ j, 9/50 ≤ X j ∧ X j ≤ 6/25)
    (hpair : ∀ i, 9/25 ≤ X i + X (i+2) ∧ X i + X (i+2) ≤ 21/50)
    (i : C) (b : Bool) :
    1/3 ≤ fraction X i b ∧ fraction X i b ≤ 4/5 := by
  have hx := hX (pivot i b)
  have hp := hpair i
  have hpos : 0 < X (pivot i b) := by linarith only [hx.1]
  unfold fraction residual
  constructor
  · apply (le_div_iff₀ hpos).mpr
    linarith only [hx.2, hp.2]
  · apply (div_le_iff₀ hpos).mpr
    linarith only [hx.1, hp.1]

theorem half_mass (X : C → ℝ) (hpos : ∀ j, 0 < X j)
    (i : C) (b : Bool) :
    (∑ j, coeff (fraction X) i b j * X j) = 1/2 := by
  have h0 := ne_of_gt (hpos 0)
  have h1 := ne_of_gt (hpos 1)
  have h2 := ne_of_gt (hpos 2)
  have h3 := ne_of_gt (hpos 3)
  have h4 := ne_of_gt (hpos 4)
  fin_cases i <;> cases b <;>
    norm_num [sum_fin5, coeff, pivot, fraction, residual] <;>
    field_simp [h0,h1,h2,h3,h4] <;> ring

theorem template_cost (X : C → ℝ) (hpos : ∀ j, 0 < X j)
    (i : C) (b : Bool) :
    classCost (fraction X) (template X) i b =
      2 * residual X i * (if b then X i else X (i+2)) := by
  have h0 := ne_of_gt (hpos 0)
  have h1 := ne_of_gt (hpos 1)
  have h2 := ne_of_gt (hpos 2)
  have h3 := ne_of_gt (hpos 3)
  have h4 := ne_of_gt (hpos 4)
  fin_cases i <;> cases b <;>
    norm_num [classCost, template, sum_fin5, coeff, pivot, fraction, residual, cycAdj] <;>
    field_simp [h0,h1,h2,h3,h4] <;> ring

theorem template_mean (X : C → ℝ) (hsum : (∑ j, X j) = 1)
    (hpos : ∀ j, 0 < X j) :
    mean10 (classCost (fraction X) (template X)) =
      1/25 - (∑ i, (X i + X (i+2) - 2/5)^2)/5 := by
  have h4 : X 4 = 1 - X 0 - X 1 - X 2 - X 3 := by
    rw [sum_fin5] at hsum
    linarith only [hsum]
  simp_rw [template_cost X hpos]
  norm_num [mean10, sum_fin5, residual]
  rw [h4]
  ring

theorem template_mean_le (X : C → ℝ) (hsum : (∑ j, X j) = 1)
    (hpos : ∀ j, 0 < X j) :
    mean10 (classCost (fraction X) (template X)) ≤ 1/25 := by
  rw [template_mean X hsum hpos]
  have h : 0 ≤ ∑ i, (X i + X (i+2) - 2/5)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith only [h]

theorem class_mean_comparison (λ : C → Bool → ℝ) (X : C → ℝ)
    (E : C → C → ℝ)
    (hλ : ∀ i b, 1/3 ≤ λ i b ∧ λ i b ≤ 4/5)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y) :
    mean10 (classCost λ E) ≤ mean10 (classCost λ (template X)) -
      (1/15) * missing X E + (3/5) * illegal E := by
  have hp (x y : C) :
      pairMean λ x y * E x y ≤ pairMean λ x y * template X x y -
        (1/15) * (if cycAdj x y then X x * X y - E x y else 0) +
        (3/5) * (if cycAdj x y then 0 else E x y) := by
    by_cases h : cycAdj x y
    · have hμ := pairMean_legal λ hλ x y h
      have hd := sub_nonneg.mpr (hcap x y h)
      have hm := mul_nonneg (sub_nonneg.mpr hμ) hd
      simp only [template, if_pos h, mul_zero, add_zero]
      nlinarith only [hm]
    · have hμ := pairMean_illegal λ hλ x y h
      have hm := mul_le_mul_of_nonneg_right hμ (hE x y)
      simpa only [template, if_neg h, mul_zero, sub_zero, zero_add] using hm
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset C)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset C)) => hp x y))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [mean_classCost, mean_classCost]
  exact h

theorem exists_class_half (X : C → ℝ) (E : C → C → ℝ)
    (hsum : (∑ j, X j) = 1)
    (hX : ∀ j, 9/50 ≤ X j ∧ X j ≤ 6/25)
    (hpair : ∀ i, 9/25 ≤ X i + X (i+2) ∧ X i + X (i+2) ≤ 21/50)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y)
    (hdefect : illegal E ≤ missing X E / 9) :
    ∃ a : C → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) ∧
      (∑ j, a j * X j) = 1/2 ∧
      (∑ x, ∑ y, a x * a y * E x y) ≤ 1/25 := by
  have hpos : ∀ j, 0 < X j := fun j => lt_of_lt_of_le (by norm_num) (hX j).1
  have hλ := fraction_bounds X hX hpair
  have hcmp := class_mean_comparison (fraction X) X E hλ hE hcap
  have hideal := template_mean_le X hsum hpos
  have hmean : mean10 (classCost (fraction X) E) ≤ 1/25 := by
    linarith only [hcmp, hideal, hdefect]
  have hex : ∃ i b, classCost (fraction X) E i b ≤ 1/25 := by
    by_contra h
    push_neg at h
    unfold mean10 at hmean
    rw [sum_fin5] at hmean
    linarith only [hmean, h 0 false, h 0 true, h 1 false, h 1 true,
      h 2 false, h 2 true, h 3 false, h 3 true, h 4 false, h 4 true]
  obtain ⟨i,b,h⟩ := hex
  exact ⟨coeff (fraction X) i b, fun j => coeff_bounds _ hλ i j b,
    half_mass X hpos i b, h⟩

end
end MathFleetC5Deletion
