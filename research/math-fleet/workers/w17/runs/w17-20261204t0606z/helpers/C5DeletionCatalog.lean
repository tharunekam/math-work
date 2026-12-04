import Mathlib

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace MathFleetC5Deletion
noncomputable section
open scoped BigOperators

abbrev C := Fin 5

private theorem cadd_0_1 : (0 : C) + 1 = 1 := rfl
private theorem cadd_0_2 : (0 : C) + 2 = 2 := rfl
private theorem cadd_0_3 : (0 : C) + 3 = 3 := rfl
private theorem cadd_0_4 : (0 : C) + 4 = 4 := rfl
private theorem cadd_1_1 : (1 : C) + 1 = 2 := rfl
private theorem cadd_1_2 : (1 : C) + 2 = 3 := rfl
private theorem cadd_1_3 : (1 : C) + 3 = 4 := rfl
private theorem cadd_1_4 : (1 : C) + 4 = 0 := rfl
private theorem cadd_2_1 : (2 : C) + 1 = 3 := rfl
private theorem cadd_2_2 : (2 : C) + 2 = 4 := rfl
private theorem cadd_2_3 : (2 : C) + 3 = 0 := rfl
private theorem cadd_2_4 : (2 : C) + 4 = 1 := rfl
private theorem cadd_3_1 : (3 : C) + 1 = 4 := rfl
private theorem cadd_3_2 : (3 : C) + 2 = 0 := rfl
private theorem cadd_3_3 : (3 : C) + 3 = 1 := rfl
private theorem cadd_3_4 : (3 : C) + 4 = 2 := rfl
private theorem cadd_4_1 : (4 : C) + 1 = 0 := rfl
private theorem cadd_4_2 : (4 : C) + 2 = 1 := rfl
private theorem cadd_4_3 : (4 : C) + 3 = 2 := rfl
private theorem cadd_4_4 : (4 : C) + 4 = 3 := rfl

def cycAdj (i j : C) : Prop := j = i + 1 ∨ i = j + 1
instance : DecidableRel cycAdj := fun i j => by unfold cycAdj; infer_instance

theorem sum_fin5 (f : C → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset C) = {0, 1, 2, 3, 4} := by decide
  norm_num [hu, Fin.ext_iff] <;> ring

def pivot (i : C) (b : Bool) : C := if b then i + 4 else i + 3

def coeff (lam : C → Bool → ℝ) (i : C) (b : Bool) (j : C) : ℝ :=
  if j = i ∨ j = i + 2 then 1 else if j = pivot i b then lam i b else 0

def mean10 (f : C → Bool → ℝ) : ℝ :=
  (∑ i, (f i false + f i true)) / 10

def pairMean (lam : C → Bool → ℝ) (x y : C) : ℝ :=
  mean10 (fun i b => coeff lam i b x * coeff lam i b y)

def residual (X : C → ℝ) (i : C) : ℝ := 1/2 - X i - X (i+2)

def fraction (X : C → ℝ) (i : C) (b : Bool) : ℝ :=
  residual X i / X (pivot i b)

def classCost (lam : C → Bool → ℝ) (E : C → C → ℝ) (i : C) (b : Bool) : ℝ :=
  ∑ x, ∑ y, coeff lam i b x * coeff lam i b y * E x y

def template (X : C → ℝ) (x y : C) : ℝ :=
  if cycAdj x y then X x * X y else 0

def missing (X : C → ℝ) (E : C → C → ℝ) : ℝ :=
  ∑ x, ∑ y, if cycAdj x y then X x * X y - E x y else 0

def illegal (E : C → C → ℝ) : ℝ :=
  ∑ x, ∑ y, if cycAdj x y then 0 else E x y

theorem coeff_bounds (lam : C → Bool → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 4/5) (i j : C) (b : Bool) :
    0 ≤ coeff lam i b j ∧ coeff lam i b j ≤ 1 := by
  have h := hlam i b
  unfold coeff
  split_ifs <;> constructor <;> linarith

theorem pairMean_legal (lam : C → Bool → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 4/5)
    (x y : C) (h : cycAdj x y) : 1/15 ≤ pairMean lam x y := by
  have h0f := hlam 0 false
  have h0t := hlam 0 true
  have h1f := hlam 1 false
  have h1t := hlam 1 true
  have h2f := hlam 2 false
  have h2t := hlam 2 true
  have h3f := hlam 3 false
  have h3t := hlam 3 true
  have h4f := hlam 4 false
  have h4t := hlam 4 true
  fin_cases x <;> fin_cases y <;>
    norm_num [cycAdj, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] at h <;>
    norm_num [pairMean, mean10, sum_fin5, coeff, pivot, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] <;>
    linarith only [h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, h4f, h4t]

theorem pairMean_illegal (lam : C → Bool → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 4/5)
    (x y : C) (h : ¬ cycAdj x y) : pairMean lam x y ≤ 3/5 := by
  have h0f := hlam 0 false
  have h0t := hlam 0 true
  have h1f := hlam 1 false
  have h1t := hlam 1 true
  have h2f := hlam 2 false
  have h2t := hlam 2 true
  have h3f := hlam 3 false
  have h3t := hlam 3 true
  have h4f := hlam 4 false
  have h4t := hlam 4 true
  fin_cases x <;> fin_cases y <;>
    norm_num [cycAdj, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] at h <;>
    norm_num [pairMean, mean10, sum_fin5, coeff, pivot, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] <;>
    nlinarith only [h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, h4f, h4t]

theorem mean10_sum {T : Type*} [Fintype T] (f : T → C → Bool → ℝ) :
    mean10 (fun i b => ∑ t, f t i b) = ∑ t, mean10 (f t) := by
  simp only [mean10, Finset.sum_add_distrib, add_div, Finset.sum_div]
  apply congrArg₂ (fun x y : ℝ => x+y) <;> exact Finset.sum_comm

theorem mean10_mul (f : C → Bool → ℝ) (a : ℝ) :
    mean10 (fun i b => f i b * a) = mean10 f * a := by
  simp only [mean10, ← add_mul, ← Finset.sum_mul]
  ring

theorem mean_classCost (lam : C → Bool → ℝ) (E : C → C → ℝ) :
    mean10 (classCost lam E) = ∑ x, ∑ y, pairMean lam x y * E x y := by
  unfold classCost
  rw [mean10_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mean10_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact mean10_mul (fun i b => coeff lam i b x * coeff lam i b y) (E x y)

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
  rw [sum_fin5]
  fin_cases i <;> cases b
  · change (1 * X 0 + 0 * X 1 + 1 * X 2 + ((1/2 - X 0 - X 2) / X 3) * X 3 + 0 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (1 * X 0 + 0 * X 1 + 1 * X 2 + 0 * X 3 + ((1/2 - X 0 - X 2) / X 4) * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (0 * X 0 + 1 * X 1 + 0 * X 2 + 1 * X 3 + ((1/2 - X 1 - X 3) / X 4) * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (((1/2 - X 1 - X 3) / X 0) * X 0 + 1 * X 1 + 0 * X 2 + 1 * X 3 + 0 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (((1/2 - X 2 - X 4) / X 0) * X 0 + 0 * X 1 + 1 * X 2 + 0 * X 3 + 1 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (0 * X 0 + ((1/2 - X 2 - X 4) / X 1) * X 1 + 1 * X 2 + 0 * X 3 + 1 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (1 * X 0 + ((1/2 - X 3 - X 0) / X 1) * X 1 + 0 * X 2 + 1 * X 3 + 0 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (1 * X 0 + 0 * X 1 + ((1/2 - X 3 - X 0) / X 2) * X 2 + 1 * X 3 + 0 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (0 * X 0 + 1 * X 1 + ((1/2 - X 4 - X 1) / X 2) * X 2 + 0 * X 3 + 1 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (0 * X 0 + 1 * X 1 + 0 * X 2 + ((1/2 - X 4 - X 1) / X 3) * X 3 + 1 * X 4) = 1/2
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
  simp only [classCost, sum_fin5]
  fin_cases i <;> cases b
  · change ((1 * 1 * 0 + 1 * 0 * (X 0 * X 1) + 1 * 1 * 0 + 1 * ((1/2 - X 0 - X 2) / X 3) * 0 + 1 * 0 * (X 0 * X 4)) +
      (0 * 1 * (X 1 * X 0) + 0 * 0 * 0 + 0 * 1 * (X 1 * X 2) + 0 * ((1/2 - X 0 - X 2) / X 3) * 0 + 0 * 0 * 0) +
      (1 * 1 * 0 + 1 * 0 * (X 2 * X 1) + 1 * 1 * 0 + 1 * ((1/2 - X 0 - X 2) / X 3) * (X 2 * X 3) + 1 * 0 * 0) +
      (((1/2 - X 0 - X 2) / X 3) * 1 * 0 + ((1/2 - X 0 - X 2) / X 3) * 0 * 0 + ((1/2 - X 0 - X 2) / X 3) * 1 * (X 3 * X 2) + ((1/2 - X 0 - X 2) / X 3) * ((1/2 - X 0 - X 2) / X 3) * 0 + ((1/2 - X 0 - X 2) / X 3) * 0 * (X 3 * X 4)) +
      (0 * 1 * (X 4 * X 0) + 0 * 0 * 0 + 0 * 1 * 0 + 0 * ((1/2 - X 0 - X 2) / X 3) * (X 4 * X 3) + 0 * 0 * 0)) = 2 * (1/2 - X 0 - X 2) * X 2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((1 * 1 * 0 + 1 * 0 * (X 0 * X 1) + 1 * 1 * 0 + 1 * 0 * 0 + 1 * ((1/2 - X 0 - X 2) / X 4) * (X 0 * X 4)) +
      (0 * 1 * (X 1 * X 0) + 0 * 0 * 0 + 0 * 1 * (X 1 * X 2) + 0 * 0 * 0 + 0 * ((1/2 - X 0 - X 2) / X 4) * 0) +
      (1 * 1 * 0 + 1 * 0 * (X 2 * X 1) + 1 * 1 * 0 + 1 * 0 * (X 2 * X 3) + 1 * ((1/2 - X 0 - X 2) / X 4) * 0) +
      (0 * 1 * 0 + 0 * 0 * 0 + 0 * 1 * (X 3 * X 2) + 0 * 0 * 0 + 0 * ((1/2 - X 0 - X 2) / X 4) * (X 3 * X 4)) +
      (((1/2 - X 0 - X 2) / X 4) * 1 * (X 4 * X 0) + ((1/2 - X 0 - X 2) / X 4) * 0 * 0 + ((1/2 - X 0 - X 2) / X 4) * 1 * 0 + ((1/2 - X 0 - X 2) / X 4) * 0 * (X 4 * X 3) + ((1/2 - X 0 - X 2) / X 4) * ((1/2 - X 0 - X 2) / X 4) * 0)) = 2 * (1/2 - X 0 - X 2) * X 0
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((0 * 0 * 0 + 0 * 1 * (X 0 * X 1) + 0 * 0 * 0 + 0 * 1 * 0 + 0 * ((1/2 - X 1 - X 3) / X 4) * (X 0 * X 4)) +
      (1 * 0 * (X 1 * X 0) + 1 * 1 * 0 + 1 * 0 * (X 1 * X 2) + 1 * 1 * 0 + 1 * ((1/2 - X 1 - X 3) / X 4) * 0) +
      (0 * 0 * 0 + 0 * 1 * (X 2 * X 1) + 0 * 0 * 0 + 0 * 1 * (X 2 * X 3) + 0 * ((1/2 - X 1 - X 3) / X 4) * 0) +
      (1 * 0 * 0 + 1 * 1 * 0 + 1 * 0 * (X 3 * X 2) + 1 * 1 * 0 + 1 * ((1/2 - X 1 - X 3) / X 4) * (X 3 * X 4)) +
      (((1/2 - X 1 - X 3) / X 4) * 0 * (X 4 * X 0) + ((1/2 - X 1 - X 3) / X 4) * 1 * 0 + ((1/2 - X 1 - X 3) / X 4) * 0 * 0 + ((1/2 - X 1 - X 3) / X 4) * 1 * (X 4 * X 3) + ((1/2 - X 1 - X 3) / X 4) * ((1/2 - X 1 - X 3) / X 4) * 0)) = 2 * (1/2 - X 1 - X 3) * X 3
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((((1/2 - X 1 - X 3) / X 0) * ((1/2 - X 1 - X 3) / X 0) * 0 + ((1/2 - X 1 - X 3) / X 0) * 1 * (X 0 * X 1) + ((1/2 - X 1 - X 3) / X 0) * 0 * 0 + ((1/2 - X 1 - X 3) / X 0) * 1 * 0 + ((1/2 - X 1 - X 3) / X 0) * 0 * (X 0 * X 4)) +
      (1 * ((1/2 - X 1 - X 3) / X 0) * (X 1 * X 0) + 1 * 1 * 0 + 1 * 0 * (X 1 * X 2) + 1 * 1 * 0 + 1 * 0 * 0) +
      (0 * ((1/2 - X 1 - X 3) / X 0) * 0 + 0 * 1 * (X 2 * X 1) + 0 * 0 * 0 + 0 * 1 * (X 2 * X 3) + 0 * 0 * 0) +
      (1 * ((1/2 - X 1 - X 3) / X 0) * 0 + 1 * 1 * 0 + 1 * 0 * (X 3 * X 2) + 1 * 1 * 0 + 1 * 0 * (X 3 * X 4)) +
      (0 * ((1/2 - X 1 - X 3) / X 0) * (X 4 * X 0) + 0 * 1 * 0 + 0 * 0 * 0 + 0 * 1 * (X 4 * X 3) + 0 * 0 * 0)) = 2 * (1/2 - X 1 - X 3) * X 1
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((((1/2 - X 2 - X 4) / X 0) * ((1/2 - X 2 - X 4) / X 0) * 0 + ((1/2 - X 2 - X 4) / X 0) * 0 * (X 0 * X 1) + ((1/2 - X 2 - X 4) / X 0) * 1 * 0 + ((1/2 - X 2 - X 4) / X 0) * 0 * 0 + ((1/2 - X 2 - X 4) / X 0) * 1 * (X 0 * X 4)) +
      (0 * ((1/2 - X 2 - X 4) / X 0) * (X 1 * X 0) + 0 * 0 * 0 + 0 * 1 * (X 1 * X 2) + 0 * 0 * 0 + 0 * 1 * 0) +
      (1 * ((1/2 - X 2 - X 4) / X 0) * 0 + 1 * 0 * (X 2 * X 1) + 1 * 1 * 0 + 1 * 0 * (X 2 * X 3) + 1 * 1 * 0) +
      (0 * ((1/2 - X 2 - X 4) / X 0) * 0 + 0 * 0 * 0 + 0 * 1 * (X 3 * X 2) + 0 * 0 * 0 + 0 * 1 * (X 3 * X 4)) +
      (1 * ((1/2 - X 2 - X 4) / X 0) * (X 4 * X 0) + 1 * 0 * 0 + 1 * 1 * 0 + 1 * 0 * (X 4 * X 3) + 1 * 1 * 0)) = 2 * (1/2 - X 2 - X 4) * X 4
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((0 * 0 * 0 + 0 * ((1/2 - X 2 - X 4) / X 1) * (X 0 * X 1) + 0 * 1 * 0 + 0 * 0 * 0 + 0 * 1 * (X 0 * X 4)) +
      (((1/2 - X 2 - X 4) / X 1) * 0 * (X 1 * X 0) + ((1/2 - X 2 - X 4) / X 1) * ((1/2 - X 2 - X 4) / X 1) * 0 + ((1/2 - X 2 - X 4) / X 1) * 1 * (X 1 * X 2) + ((1/2 - X 2 - X 4) / X 1) * 0 * 0 + ((1/2 - X 2 - X 4) / X 1) * 1 * 0) +
      (1 * 0 * 0 + 1 * ((1/2 - X 2 - X 4) / X 1) * (X 2 * X 1) + 1 * 1 * 0 + 1 * 0 * (X 2 * X 3) + 1 * 1 * 0) +
      (0 * 0 * 0 + 0 * ((1/2 - X 2 - X 4) / X 1) * 0 + 0 * 1 * (X 3 * X 2) + 0 * 0 * 0 + 0 * 1 * (X 3 * X 4)) +
      (1 * 0 * (X 4 * X 0) + 1 * ((1/2 - X 2 - X 4) / X 1) * 0 + 1 * 1 * 0 + 1 * 0 * (X 4 * X 3) + 1 * 1 * 0)) = 2 * (1/2 - X 2 - X 4) * X 2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((1 * 1 * 0 + 1 * ((1/2 - X 3 - X 0) / X 1) * (X 0 * X 1) + 1 * 0 * 0 + 1 * 1 * 0 + 1 * 0 * (X 0 * X 4)) +
      (((1/2 - X 3 - X 0) / X 1) * 1 * (X 1 * X 0) + ((1/2 - X 3 - X 0) / X 1) * ((1/2 - X 3 - X 0) / X 1) * 0 + ((1/2 - X 3 - X 0) / X 1) * 0 * (X 1 * X 2) + ((1/2 - X 3 - X 0) / X 1) * 1 * 0 + ((1/2 - X 3 - X 0) / X 1) * 0 * 0) +
      (0 * 1 * 0 + 0 * ((1/2 - X 3 - X 0) / X 1) * (X 2 * X 1) + 0 * 0 * 0 + 0 * 1 * (X 2 * X 3) + 0 * 0 * 0) +
      (1 * 1 * 0 + 1 * ((1/2 - X 3 - X 0) / X 1) * 0 + 1 * 0 * (X 3 * X 2) + 1 * 1 * 0 + 1 * 0 * (X 3 * X 4)) +
      (0 * 1 * (X 4 * X 0) + 0 * ((1/2 - X 3 - X 0) / X 1) * 0 + 0 * 0 * 0 + 0 * 1 * (X 4 * X 3) + 0 * 0 * 0)) = 2 * (1/2 - X 3 - X 0) * X 0
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((1 * 1 * 0 + 1 * 0 * (X 0 * X 1) + 1 * ((1/2 - X 3 - X 0) / X 2) * 0 + 1 * 1 * 0 + 1 * 0 * (X 0 * X 4)) +
      (0 * 1 * (X 1 * X 0) + 0 * 0 * 0 + 0 * ((1/2 - X 3 - X 0) / X 2) * (X 1 * X 2) + 0 * 1 * 0 + 0 * 0 * 0) +
      (((1/2 - X 3 - X 0) / X 2) * 1 * 0 + ((1/2 - X 3 - X 0) / X 2) * 0 * (X 2 * X 1) + ((1/2 - X 3 - X 0) / X 2) * ((1/2 - X 3 - X 0) / X 2) * 0 + ((1/2 - X 3 - X 0) / X 2) * 1 * (X 2 * X 3) + ((1/2 - X 3 - X 0) / X 2) * 0 * 0) +
      (1 * 1 * 0 + 1 * 0 * 0 + 1 * ((1/2 - X 3 - X 0) / X 2) * (X 3 * X 2) + 1 * 1 * 0 + 1 * 0 * (X 3 * X 4)) +
      (0 * 1 * (X 4 * X 0) + 0 * 0 * 0 + 0 * ((1/2 - X 3 - X 0) / X 2) * 0 + 0 * 1 * (X 4 * X 3) + 0 * 0 * 0)) = 2 * (1/2 - X 3 - X 0) * X 3
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((0 * 0 * 0 + 0 * 1 * (X 0 * X 1) + 0 * ((1/2 - X 4 - X 1) / X 2) * 0 + 0 * 0 * 0 + 0 * 1 * (X 0 * X 4)) +
      (1 * 0 * (X 1 * X 0) + 1 * 1 * 0 + 1 * ((1/2 - X 4 - X 1) / X 2) * (X 1 * X 2) + 1 * 0 * 0 + 1 * 1 * 0) +
      (((1/2 - X 4 - X 1) / X 2) * 0 * 0 + ((1/2 - X 4 - X 1) / X 2) * 1 * (X 2 * X 1) + ((1/2 - X 4 - X 1) / X 2) * ((1/2 - X 4 - X 1) / X 2) * 0 + ((1/2 - X 4 - X 1) / X 2) * 0 * (X 2 * X 3) + ((1/2 - X 4 - X 1) / X 2) * 1 * 0) +
      (0 * 0 * 0 + 0 * 1 * 0 + 0 * ((1/2 - X 4 - X 1) / X 2) * (X 3 * X 2) + 0 * 0 * 0 + 0 * 1 * (X 3 * X 4)) +
      (1 * 0 * (X 4 * X 0) + 1 * 1 * 0 + 1 * ((1/2 - X 4 - X 1) / X 2) * 0 + 1 * 0 * (X 4 * X 3) + 1 * 1 * 0)) = 2 * (1/2 - X 4 - X 1) * X 1
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((0 * 0 * 0 + 0 * 1 * (X 0 * X 1) + 0 * 0 * 0 + 0 * ((1/2 - X 4 - X 1) / X 3) * 0 + 0 * 1 * (X 0 * X 4)) +
      (1 * 0 * (X 1 * X 0) + 1 * 1 * 0 + 1 * 0 * (X 1 * X 2) + 1 * ((1/2 - X 4 - X 1) / X 3) * 0 + 1 * 1 * 0) +
      (0 * 0 * 0 + 0 * 1 * (X 2 * X 1) + 0 * 0 * 0 + 0 * ((1/2 - X 4 - X 1) / X 3) * (X 2 * X 3) + 0 * 1 * 0) +
      (((1/2 - X 4 - X 1) / X 3) * 0 * 0 + ((1/2 - X 4 - X 1) / X 3) * 1 * 0 + ((1/2 - X 4 - X 1) / X 3) * 0 * (X 3 * X 2) + ((1/2 - X 4 - X 1) / X 3) * ((1/2 - X 4 - X 1) / X 3) * 0 + ((1/2 - X 4 - X 1) / X 3) * 1 * (X 3 * X 4)) +
      (1 * 0 * (X 4 * X 0) + 1 * 1 * 0 + 1 * 0 * 0 + 1 * ((1/2 - X 4 - X 1) / X 3) * (X 4 * X 3) + 1 * 1 * 0)) = 2 * (1/2 - X 4 - X 1) * X 4
    field_simp [h0,h1,h2,h3,h4] <;> ring

theorem template_mean (X : C → ℝ) (hsum : (∑ j, X j) = 1)
    (hpos : ∀ j, 0 < X j) :
    mean10 (classCost (fraction X) (template X)) =
      1/25 - (∑ i, (X i + X (i+2) - 2/5)^2)/5 := by
  have h4 : X 4 = 1 - X 0 - X 1 - X 2 - X 3 := by
    rw [sum_fin5] at hsum
    linarith only [hsum]
  unfold mean10
  simp_rw [template_cost X hpos]
  norm_num [sum_fin5, residual, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4]
  rw [h4]
  ring

theorem template_mean_le (X : C → ℝ) (hsum : (∑ j, X j) = 1)
    (hpos : ∀ j, 0 < X j) :
    mean10 (classCost (fraction X) (template X)) ≤ 1/25 := by
  rw [template_mean X hsum hpos]
  have h : 0 ≤ ∑ i, (X i + X (i+2) - 2/5)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith only [h]

theorem class_mean_comparison (lam : C → Bool → ℝ) (X : C → ℝ)
    (E : C → C → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 4/5)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y) :
    mean10 (classCost lam E) ≤ mean10 (classCost lam (template X)) -
      (1/15) * missing X E + (3/5) * illegal E := by
  have hp (x y : C) :
      pairMean lam x y * E x y ≤ pairMean lam x y * template X x y -
        (1/15) * (if cycAdj x y then X x * X y - E x y else 0) +
        (3/5) * (if cycAdj x y then 0 else E x y) := by
    by_cases h : cycAdj x y
    · have hμ := pairMean_legal lam hlam x y h
      have hd := sub_nonneg.mpr (hcap x y h)
      have hm := mul_nonneg (sub_nonneg.mpr hμ) hd
      simp only [template, if_pos h, mul_zero, add_zero]
      nlinarith only [hm]
    · have hμ := pairMean_illegal lam hlam x y h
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
  have hlam := fraction_bounds X hX hpair
  have hcmp := class_mean_comparison (fraction X) X E hlam hE hcap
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
  exact ⟨coeff (fraction X) i b, fun j => coeff_bounds _ hlam i j b,
    half_mass X hpos i b, h⟩

theorem good_mass_bounds (y : C → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1-e)
    (hind : ∀ i, y i + y (i+2) ≤ 2/5) (i : C) :
    1/5-e ≤ y i ∧ y i ≤ 1/5+e := by
  have h0 : y 0 + y 2 ≤ 2/5 := hind 0
  have h1 : y 1 + y 3 ≤ 2/5 := hind 1
  have h2 : y 2 + y 4 ≤ 2/5 := hind 2
  have h3 : y 3 + y 0 ≤ 2/5 := hind 3
  have h4 : y 4 + y 1 ≤ 2/5 := hind 4
  rw [sum_fin5] at hsum
  fin_cases i
  · change 1/5-e ≤ y 0 ∧ y 0 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]
  · change 1/5-e ≤ y 1 ∧ y 1 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]
  · change 1/5-e ≤ y 2 ∧ y 2 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]
  · change 1/5-e ≤ y 3 ∧ y 3 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]
  · change 1/5-e ≤ y 4 ∧ y 4 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]

theorem nonnegative_class_pair_le_sum (z : C → ℝ) (e : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hsum : (∑ i, z i) = e) (i : C) :
    z i + z (i+2) ≤ e := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  rw [sum_fin5] at hsum
  fin_cases i
  · change z 0 + z 2 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]
  · change z 1 + z 3 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]
  · change z 2 + z 4 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]
  · change z 3 + z 0 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]
  · change z 4 + z 1 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]

theorem reassigned_bounds (y z : C → ℝ) (e : ℝ)
    (hy : (∑ i, y i) = 1-e)
    (hind : ∀ i, y i + y (i+2) ≤ 2/5)
    (hz : ∀ i, 0 ≤ z i) (hsz : (∑ i, z i) = e)
    (he : e ≤ 1/50) :
    (∑ i, (y i+z i)) = 1 ∧
    (∀ i, 9/50 ≤ y i ∧ 9/50 ≤ y i+z i ∧ y i+z i ≤ 6/25) ∧
    (∀ i, 9/25 ≤ (y i+z i)+(y (i+2)+z (i+2)) ∧
      (y i+z i)+(y (i+2)+z (i+2)) ≤ 21/50) := by
  have hyb := good_mass_bounds y e hy hind
  have hzb (i : C) : z i ≤ e := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset C)) => hz j)
      (Finset.mem_univ i)
    rwa [hsz] at h
  constructor
  · rw [Finset.sum_add_distrib, hy, hsz]
    ring
  constructor
  · intro i
    have hb := hyb i
    have h0 := hz i
    have hu := hzb i
    constructor
    · linarith only [hb.1, he]
    constructor
    · linarith only [hb.1, he, h0]
    · linarith only [hb.2, hu, he]
  · intro i
    have hb0 := hyb i
    have hb2 := hyb (i+2)
    have hz0 := hz i
    have hz2 := hz (i+2)
    have hzp := nonnegative_class_pair_le_sum z e hz hsz i
    have hyp := hind i
    constructor
    · linarith only [hb0.1,hb2.1,hz0,hz2,he]
    · linarith only [hyp,hzp,he]

end
end MathFleetC5Deletion


open scoped BigOperators

namespace MathFleetC5Deletion

universe u
variable {V : Type u}

/-- The five-cycle adjacency convention used throughout the deletion collar. -/
def cycleAdj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

instance cycleAdj_decidable : DecidableRel cycleAdj := fun i j => by
  unfold cycleAdj
  infer_instance

theorem cycleAdj_symm (i j : Fin 5) : cycleAdj i j ↔ cycleAdj j i := by
  simp only [cycleAdj, or_comm]

/-- Two types that are not adjacent have a common legal neighbor type. -/
theorem common_cycle_neighbor :
    ∀ i j : Fin 5, ¬ cycleAdj i j →
      ∃ k : Fin 5, cycleAdj i k ∧ cycleAdj j k := by
  decide

/-- A finite weighted charging bound.  No symmetry assumption is needed:
we bound the two endpoint charges by the full square of the vertex set. -/
theorem finite_charge_bound
    (s : Finset V) (w l : V → ℝ) (K : V → V → Prop)
    [DecidableRel K] (c : ℝ)
    (hw : ∀ v ∈ s, 0 ≤ w v)
    (hl : ∀ v ∈ s, 0 ≤ l v)
    (hcharge : ∀ u ∈ s, ∀ v ∈ s, K u v → c ≤ l u + l v) :
    c * (∑ u ∈ s, ∑ v ∈ s, if K u v then w u * w v else 0) ≤
      2 * (∑ u ∈ s, w u) * (∑ u ∈ s, w u * l u) := by
  have hp (u : V) (hu : u ∈ s) (v : V) (hv : v ∈ s) :
      c * (if K u v then w u * w v else 0) ≤
        w u * w v * (l u + l v) := by
    by_cases h : K u v
    · simp only [h, if_true]
      calc
        c * (w u * w v) ≤ (l u + l v) * (w u * w v) :=
          mul_le_mul_of_nonneg_right (hcharge u hu v hv h)
            (mul_nonneg (hw u hu) (hw v hv))
        _ = w u * w v * (l u + l v) := by ring
    · simp only [h, if_false, mul_zero]
      exact mul_nonneg (mul_nonneg (hw u hu) (hw v hv))
        (add_nonneg (hl u hu) (hl v hv))
  calc
    c * (∑ u ∈ s, ∑ v ∈ s, if K u v then w u * w v else 0) =
        ∑ u ∈ s, ∑ v ∈ s, c * (if K u v then w u * w v else 0) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ u ∈ s, ∑ v ∈ s, w u * w v * (l u + l v) := by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.sum_le_sum (fun v hv => hp u hu v hv)
    _ = (∑ u ∈ s, w u * l u) * (∑ v ∈ s, w v) +
        (∑ u ∈ s, w u) * (∑ v ∈ s, w v * l v) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = 2 * (∑ u ∈ s, w u) * (∑ u ∈ s, w u * l u) := by ring

section GoodClasses

variable [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
variable (g : V → Fin 5) (G : Finset V) (w : V → ℝ)

/-- Mass of one original good class. -/
def goodClassMass (j : Fin 5) : ℝ :=
  ∑ z ∈ G, if g z = j then w z else 0

/-- Missing legal adjacency from a vertex into the original good set. -/
def missingGood (u : V) : ℝ :=
  ∑ z ∈ G, if cycleAdj (g u) (g z) ∧ ¬ R u z then w z else 0

theorem missingGood_nonneg
    (hw : ∀ z ∈ G, 0 ≤ w z) (u : V) :
    0 ≤ missingGood R g G w u := by
  unfold missingGood
  apply Finset.sum_nonneg
  intro z hz
  split_ifs <;> simp_all

/-- If two vertices have disjoint neighborhoods in a shared legal good class,
their combined missing legal adjacency pays for the whole class. -/
theorem shared_class_charge
    (hw : ∀ z ∈ G, 0 ≤ w z)
    (u v : V) (j : Fin 5)
    (hu : cycleAdj (g u) j) (hv : cycleAdj (g v) j)
    (hdisj : ∀ z ∈ G, ¬ (R u z ∧ R v z)) :
    goodClassMass g G w j ≤ missingGood R g G w u + missingGood R g G w v := by
  unfold goodClassMass missingGood
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  by_cases hj : g z = j
  · by_cases hru : R u z
    · have hrv : ¬ R v z := fun h => hdisj z hz ⟨hru, h⟩
      simp [hj, hu, hv, hru, hrv]
    · by_cases hrv : R v z
      · simp [hj, hu, hv, hru, hrv]
      · have h : w z ≤ w z + w z := by linarith [hw z hz]
        simpa [hj, hu, hv, hru, hrv] using h
  · simp only [hj, if_false]
    apply add_nonneg
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all

/-- Triangle-freeness supplies the disjoint-neighborhood premise. -/
theorem illegal_pair_charge
    (hw : ∀ z ∈ G, 0 ≤ w z) (c : ℝ)
    (hy : ∀ j : Fin 5, c ≤ goodClassMass g G w j)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (u v : V) (hR : R u v) (hbad : ¬ cycleAdj (g u) (g v)) :
    c ≤ missingGood R g G w u + missingGood R g G w v := by
  obtain ⟨j, hu, hv⟩ := common_cycle_neighbor (g u) (g v) hbad
  apply le_trans (hy j)
  apply shared_class_charge R g G w hw u v j hu hv
  intro z hz h
  exact htri u v z hR h.1 h.2

/-- Ordered illegal bad-bad mass is charged to unordered bad-good deficits. -/
theorem bad_bad_charge
    (B : Finset V) (hwB : ∀ u ∈ B, 0 ≤ w u) (hwG : ∀ z ∈ G, 0 ≤ w z)
    (c : ℝ) (hy : ∀ j : Fin 5, c ≤ goodClassMass g G w j)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False) :
    c * (∑ u ∈ B, ∑ v ∈ B,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) ≤
      2 * (∑ u ∈ B, w u) * (∑ u ∈ B, w u * missingGood R g G w u) := by
  apply finite_charge_bound B w (missingGood R g G w)
    (fun u v => R u v ∧ ¬ cycleAdj (g u) (g v)) c hwB
  · intro u hu
    exact missingGood_nonneg R g G w hwG u
  · intro u hu v hv h
    exact illegal_pair_charge R g G w hwG c hy htri u v h.1 h.2

end GoodClasses

/-- Once the full ordered missing mass D contains both orientations of the
bad-good deficit L, the charge becomes c I ≤ e D. -/
theorem charge_to_ordered_missing
    (I D e L c : ℝ) (he : 0 ≤ e)
    (hcharge : c * I ≤ 2 * e * L) (hmissing : 2 * L ≤ D) :
    c * I ≤ e * D := by
  have h := mul_le_mul_of_nonneg_left hmissing he
  nlinarith

/-- Constants for deleting at most 1/50 of the weight. -/
theorem charge_constant_one_fiftieth
    (I D e L : ℝ)
    (he : e ≤ (1 : ℝ) / 50) (hL : 0 ≤ L)
    (hcharge : ((9 : ℝ) / 50) * I ≤ 2 * e * L)
    (hmissing : 2 * L ≤ D) :
    I ≤ D / 9 := by
  have hsmall : 2 * e * L ≤ L / 25 := by nlinarith
  nlinarith

section WholeVertexSums

variable [Fintype V] [DecidableEq V]

/-- Restricting a symmetric nonnegative matrix to the two oriented parts of
a cut accounts for at most its total mass. -/
theorem twice_cut_le_total
    (F : V → V → ℝ) (bad : V → Prop) [DecidablePred bad]
    (hF : ∀ u v, 0 ≤ F u v) (hsym : ∀ u v, F u v = F v u) :
    2 * (∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0) ≤
      ∑ u : V, ∑ v : V, F u v := by
  have hswap :
      (∑ u : V, ∑ v : V, if ¬ bad u ∧ bad v then F u v else 0) =
      (∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    simp only [and_comm, hsym v u]
  have hpoint (u v : V) :
      (if bad u ∧ ¬ bad v then F u v else 0) +
      (if ¬ bad u ∧ bad v then F u v else 0) ≤ F u v := by
    by_cases hu : bad u <;> by_cases hv : bad v <;>
      simp [hu, hv, hF u v]
  have hsum :
      (∑ u : V, ∑ v : V,
        ((if bad u ∧ ¬ bad v then F u v else 0) +
        (if ¬ bad u ∧ bad v then F u v else 0))) ≤
      ∑ u : V, ∑ v : V, F u v := by
    exact Finset.sum_le_sum (fun u hu =>
      Finset.sum_le_sum (fun v hv => hpoint u v))
  simp only [Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  linarith

/-- Reindex a finite weighted sum by its five class fibers. -/
theorem sum_label_fiber (g : V → Fin 5) (f : V → ℝ) (H : Fin 5 → ℝ) :
    (∑ i : Fin 5, H i * (∑ u : V, if g u = i then f u else 0)) =
      ∑ u : V, H (g u) * f u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [mul_ite, mul_zero]
  simp

/-- Double fiber reindexing for an arbitrary pair coefficient. -/
theorem sum_label_pair
    (g : V → Fin 5) (f : V → V → ℝ) (H : Fin 5 → Fin 5 → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, H i j *
      (∑ u : V, if g u = i then
        (∑ v : V, if g v = j then f u v else 0) else 0)) =
      ∑ u : V, ∑ v : V, H (g u) (g v) * f u v := by
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin 5, ∑ i : Fin 5, H i j *
      (∑ u : V, if g u = i then
        (∑ v : V, if g v = j then f u v else 0) else 0)) =
        ∑ j : Fin 5, ∑ u : V, H (g u) j *
          (∑ v : V, if g v = j then f u v else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact sum_label_fiber g
        (fun u => ∑ v : V, if g v = j then f u v else 0)
        (fun i => H i j)
    _ = ∑ u : V, ∑ j : Fin 5, H (g u) j *
          (∑ v : V, if g v = j then f u v else 0) := Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, H (g u) (g v) * f u v := by
      apply Finset.sum_congr rfl
      intro u hu
      exact sum_label_fiber g (f u) (H (g u))

end WholeVertexSums

section VertexAccounting

variable [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
variable (g : V → Fin 5) (w : V → ℝ)
variable (bad : V → Prop) [DecidablePred bad]

/-- Complete vertex-level charge, including the two orientations of the
missing bad-good edges. All actual edges incident to a good vertex must be
legal in the extended five-type template. -/
theorem ordered_illegal_le_missing_ninth
    (hw : ∀ u, 0 ≤ w u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hy : ∀ j : Fin 5,
      (9 : ℝ) / 50 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w j)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 50) :
    (∑ u : V, ∑ v : V,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) ≤
    (∑ u : V, ∑ v : V,
      if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0) / 9 := by
  classical
  let G : Finset V := Finset.univ.filter (fun z => ¬ bad z)
  let l : V → ℝ := missingGood R g G w
  let wB : V → ℝ := fun u => if bad u then w u else 0
  let K : V → V → Prop := fun u v => R u v ∧ ¬ cycleAdj (g u) (g v)
  let F : V → V → ℝ := fun u v =>
    if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0
  let e : ℝ := ∑ u : V, wB u
  let L : ℝ := ∑ u : V, wB u * l u
  let I : ℝ := ∑ u : V, ∑ v : V, if K u v then w u * w v else 0
  let D : ℝ := ∑ u : V, ∑ v : V, F u v
  have hwB (u : V) : 0 ≤ wB u := by
    dsimp [wB]
    split_ifs <;> simp_all
  have hl (u : V) : 0 ≤ l u :=
    missingGood_nonneg R g G w (fun z hz => hw z) u
  have hLn : 0 ≤ L := by
    exact Finset.sum_nonneg (fun u hu => mul_nonneg (hwB u) (hl u))
  have hF (u v : V) : 0 ≤ F u v := by
    dsimp [F]
    split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  have hFs (u v : V) : F u v = F v u := by
    by_cases ha : cycleAdj (g u) (g v)
    · have ha' : cycleAdj (g v) (g u) := (cycleAdj_symm (g u) (g v)).mp ha
      by_cases hr : R u v
      · have hr' : R v u := (hsym u v).mp hr
        simp [F, ha, ha', hr, hr']
      · have hr' : ¬ R v u := fun h => hr ((hsym u v).mpr h)
        simp [F, ha, ha', hr, hr', mul_comm]
    · have ha' : ¬ cycleAdj (g v) (g u) :=
        fun h => ha ((cycleAdj_symm (g u) (g v)).mpr h)
      simp [F, ha, ha']
  have hL :
      L = ∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0 := by
    change (∑ u : V, wB u * l u) = _
    apply Finset.sum_congr rfl
    intro u hu
    dsimp [wB, l, missingGood, G]
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hbu : bad u <;> by_cases hbV : bad v <;>
      by_cases ha : cycleAdj (g u) (g v) <;> by_cases hr : R u v <;>
      simp [F, hbu, hbV, ha, hr]
  have hmissing : 2 * L ≤ D := by
    have h := twice_cut_le_total F bad hF hFs
    rw [← hL] at h
    exact h
  have hI :
      (∑ u : V, ∑ v : V, if K u v then wB u * wB v else 0) = I := by
    change (∑ u : V, ∑ v : V, if K u v then wB u * wB v else 0) =
      ∑ u : V, ∑ v : V, if K u v then w u * w v else 0
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hk : K u v
    · have hbu : bad u := by
        by_contra h
        exact hk.2 (hlegal u v hk.1 (Or.inl h))
      have hbV : bad v := by
        by_contra h
        exact hk.2 (hlegal u v hk.1 (Or.inr h))
      simp only [hk, if_true, wB, hbu, hbV]
    · simp only [hk, if_false]
  have hc := finite_charge_bound Finset.univ wB l K ((9 : ℝ) / 50)
    (fun u hu => hwB u) (fun u hu => hl u)
    (fun u hu v hv h =>
      illegal_pair_charge R g G w (fun z hz => hw z)
        ((9 : ℝ) / 50) hy htri u v h.1 h.2)
  rw [hI] at hc
  have hc' : ((9 : ℝ) / 50) * I ≤ 2 * e * L := by
    simpa only [e, L] using hc
  have he' : e ≤ (1 : ℝ) / 50 := he
  change I ≤ D / 9
  exact charge_constant_one_fiftieth I D e L he' hLn hc' hmissing

end VertexAccounting

section ClassAccounting

variable [Fintype V] [DecidableEq V]

def classMass (g : V → Fin 5) (w : V → ℝ) (i : Fin 5) : ℝ :=
  ∑ u : V, if g u = i then w u else 0

def classPair (g : V → Fin 5) (f : V → V → ℝ) (i j : Fin 5) : ℝ :=
  ∑ u : V, if g u = i then
    (∑ v : V, if g v = j then f u v else 0) else 0

def classEnergy (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ) (i j : Fin 5) : ℝ :=
  classPair g (fun u v => if R u v then w u * w v else 0) i j

theorem classPair_nonneg
    (g : V → Fin 5) (f : V → V → ℝ) (hf : ∀ u v, 0 ≤ f u v)
    (i j : Fin 5) :
    0 ≤ classPair g f i j := by
  unfold classPair
  apply Finset.sum_nonneg
  intro u hu
  split_ifs
  · apply Finset.sum_nonneg
    intro v hv
    split_ifs <;> simp_all
  · exact le_rfl

theorem classPair_mono
    (g : V → Fin 5) (f h : V → V → ℝ)
    (hf : ∀ u v, f u v ≤ h u v) (i j : Fin 5) :
    classPair g f i j ≤ classPair g h i j := by
  unfold classPair
  apply Finset.sum_le_sum
  intro u hu
  split_ifs
  · apply Finset.sum_le_sum
    intro v hv
    split_ifs <;> simp_all
  · exact le_rfl

theorem classPair_sub
    (g : V → Fin 5) (f h : V → V → ℝ) (i j : Fin 5) :
    classPair g (fun u v => f u v - h u v) i j =
      classPair g f i j - classPair g h i j := by
  unfold classPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hi : g u = i
  · simp only [hi, if_true]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : g v = j <;> simp [hj]
  · simp [hi]

theorem classPair_product
    (g : V → Fin 5) (w : V → ℝ) (i j : Fin 5) :
    classPair g (fun u v => w u * w v) i j =
      classMass g w i * classMass g w j := by
  unfold classPair classMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hi : g u = i
  · simp only [hi, if_true]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  · simp [hi]

theorem classMass_nonneg
    (g : V → Fin 5) (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (i : Fin 5) :
    0 ≤ classMass g w i := by
  unfold classMass
  apply Finset.sum_nonneg
  intro u hu
  split_ifs <;> simp_all

theorem classMass_sum (g : V → Fin 5) (w : V → ℝ) :
    (∑ i : Fin 5, classMass g w i) = ∑ u : V, w u := by
  simpa only [classMass, one_mul] using
    sum_label_fiber g w (fun _ => (1 : ℝ))

theorem classEnergy_bounds
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (i j : Fin 5) :
    0 ≤ classEnergy R g w i j ∧
      classEnergy R g w i j ≤ classMass g w i * classMass g w j := by
  constructor
  · apply classPair_nonneg
    intro u v
    split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  · rw [← classPair_product g w i j]
    apply classPair_mono
    intro u v
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw u) (hw v)

theorem class_illegal_identity
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      if ¬ cycleAdj i j then classEnergy R g w i j else 0) =
    (∑ u : V, ∑ v : V,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) := by
  have h := sum_label_pair g
    (fun u v => if R u v then w u * w v else 0)
    (fun i j => if ¬ cycleAdj i j then (1 : ℝ) else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  change (∑ i : Fin 5, ∑ j : Fin 5,
      if ¬ cycleAdj i j then classEnergy R g w i j else 0) =
    (∑ u : V, ∑ v : V,
      if ¬ cycleAdj (g u) (g v) then
        (if R u v then w u * w v else 0) else 0) at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases ha : cycleAdj (g u) (g v) <;> by_cases hr : R u v <;>
    simp [ha, hr]

theorem class_missing_identity
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
      classMass g w i * classMass g w j - classEnergy R g w i j else 0) =
    (∑ u : V, ∑ v : V,
      if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0) := by
  have h := sum_label_pair g
    (fun u v => w u * w v - (if R u v then w u * w v else 0))
    (fun i j => if cycleAdj i j then (1 : ℝ) else 0)
  have hpair (i j : Fin 5) :
      classPair g (fun u v => w u * w v -
        (if R u v then w u * w v else 0)) i j =
      classMass g w i * classMass g w j - classEnergy R g w i j := by
    rw [classPair_sub, classPair_product]
    rfl
  change (∑ i : Fin 5, ∑ j : Fin 5, (if cycleAdj i j then (1 : ℝ) else 0) *
      classPair g (fun u v => w u * w v -
        (if R u v then w u * w v else 0)) i j) =
    (∑ u : V, ∑ v : V, (if cycleAdj (g u) (g v) then (1 : ℝ) else 0) *
      (w u * w v - (if R u v then w u * w v else 0))) at h
  simp only [hpair, ite_mul, one_mul, zero_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases ha : cycleAdj (g u) (g v) <;> by_cases hr : R u v <;>
    simp [ha, hr]

/-- Class-matrix form needed by the ten-template average theorem. -/
theorem class_illegal_le_missing_ninth
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hy : ∀ j : Fin 5,
      (9 : ℝ) / 50 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w j)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 50) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      if ¬ cycleAdj i j then classEnergy R g w i j else 0) ≤
    (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
      classMass g w i * classMass g w j - classEnergy R g w i j else 0) / 9 := by
  rw [class_illegal_identity, class_missing_identity]
  exact ordered_illegal_le_missing_ninth R g w bad hw hsym htri hlegal hy he

/-- A class coefficient lifts to exactly the corresponding vertex mass. -/
theorem lift_class_mass
    (g : V → Fin 5) (w : V → ℝ) (a : Fin 5 → ℝ) :
    (∑ i : Fin 5, a i * classMass g w i) =
      ∑ u : V, w u * a (g u) := by
  have h := sum_label_fiber g w a
  simpa only [classMass, mul_comm] using h

/-- Exact ordered-energy identity for lifting class coefficients to vertices. -/
theorem lift_class_cost
    (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ) (a : Fin 5 → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, a i * a j * classEnergy R g w i j) =
      ∑ u : V, ∑ v : V,
        if R u v then (w u * a (g u)) * (w v * a (g v)) else 0 := by
  have h := sum_label_pair g
    (fun u v => if R u v then w u * w v else 0)
    (fun i j => a i * a j)
  change (∑ i : Fin 5, ∑ j : Fin 5, a i * a j * classEnergy R g w i j) =
    (∑ u : V, ∑ v : V,
      a (g u) * a (g v) * (if R u v then w u * w v else 0)) at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hr : R u v
  · simp only [hr, if_true]
    ring
  · simp [hr]

/-- Exact split of a class into its original good and reassigned bad mass. -/
theorem classMass_good_bad
    (g : V → Fin 5) (w : V → ℝ) (bad : V → Prop) [DecidablePred bad]
    (i : Fin 5) :
    classMass g w i =
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i +
      classMass g (fun u => if bad u then w u else 0) i := by
  unfold classMass goodClassMass
  rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hb : bad u <;> by_cases hi : g u = i <;> simp [hb, hi]


end ClassAccounting

end MathFleetC5Deletion

namespace MathFleetC5Deletion

private theorem two_apart_labels_distinct :
    ∀ i : Fin 5, i ≠ i + 2 := by
  decide

private theorem two_apart_labels_independent :
    ∀ i a b : Fin 5,
      (a = i ∨ a = i + 2) → (b = i ∨ b = i + 2) → ¬ cycleAdj a b := by
  decide

/-- The two nonadjacent good fibers form a genuinely independent vertex set. -/
theorem good_two_apart_independent
    {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (g : V → Fin 5) (G : Finset V)
    (hlegal : ∀ u ∈ G, ∀ v ∈ G, R u v → cycleAdj (g u) (g v))
    (i : Fin 5) :
    ∀ u ∈ G.filter (fun z => g z = i ∨ g z = i + 2),
      ∀ v ∈ G.filter (fun z => g z = i ∨ g z = i + 2), ¬ R u v := by
  classical
  intro u hu v hv hR
  obtain ⟨huG, huLabel⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvG, hvLabel⟩ := Finset.mem_filter.mp hv
  exact two_apart_labels_independent i (g u) (g v) huLabel hvLabel
    (hlegal u huG v hvG hR)

/-- The two fibers are disjoint, so their masses add exactly. -/
theorem goodClassMass_pair_eq_sum_filter
    {V : Type*} [DecidableEq V]
    (g : V → Fin 5) (G : Finset V) (w : V → ℝ) (i : Fin 5) :
    goodClassMass g G w i + goodClassMass g G w (i + 2) =
      ∑ z ∈ G.filter (fun z => g z = i ∨ g z = i + 2), w z := by
  classical
  unfold goodClassMass
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hi : g z = i
  · have hj : g z ≠ i + 2 := by
      intro h
      exact two_apart_labels_distinct i (hi.symm.trans h)
    simp [hi, hj]
  · by_cases hj : g z = i + 2 <;> simp [hi, hj]

/-- An independent-set mass bound transfers to every nonadjacent pair of good
classes. This bridge does not require weight nonnegativity or triangle-freeness. -/
theorem goodClassMass_pair_le_of_independent_bound
    {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (g : V → Fin 5) (G : Finset V) (w : V → ℝ) (c : ℝ)
    (hlegal : ∀ u ∈ G, ∀ v ∈ G, R u v → cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) → (∑ z ∈ S, w z) ≤ c)
    (i : Fin 5) :
    goodClassMass g G w i + goodClassMass g G w (i + 2) ≤ c := by
  rw [goodClassMass_pair_eq_sum_filter]
  exact hind _ (good_two_apart_independent R g G hlegal i)

/-- The exact two-fifths interface for the deletion collar. -/
theorem goodClassMass_pair_le_two_fifths
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) → cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) → (∑ z ∈ S, w z) ≤ (2 : ℝ) / 5)
    (i : Fin 5) :
    goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i +
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w (i + 2) ≤ (2 : ℝ) / 5 := by
  refine goodClassMass_pair_le_of_independent_bound R g _ w ((2 : ℝ) / 5) ?_ hind i
  intro u hu v hv hR
  exact hlegal u v hR (Or.inl (Finset.mem_filter.mp hu).2)

end MathFleetC5Deletion

-- Append after C5DeletionTemplate.lean and C5DeletionCharge.lean.
-- Both dependency files import Mathlib and use this same namespace.

namespace MathFleetC5Deletion
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A deleted-C5 collar with an explicit total coloring. The good-pair mass
hypothesis is exactly the independent-set bound on two nonconsecutive good
classes. No claim about a global finite cover is part of this theorem. -/
theorem exists_half_of_deleted_c5_coloring
    (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ i : Fin 5,
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i +
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w (i+2) ≤ 2/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 50) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if R u v then f u * f v else 0) ≤ 1/25 := by
  classical
  let y : Fin 5 → ℝ :=
    goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w
  let z : Fin 5 → ℝ := classMass g (fun u => if bad u then w u else 0)
  let e : ℝ := ∑ u : V, if bad u then w u else 0
  let X : Fin 5 → ℝ := classMass g w
  let E : Fin 5 → Fin 5 → ℝ := classEnergy R g w
  have hsplit (i : Fin 5) : X i = y i + z i :=
    classMass_good_bad g w bad i
  have hsumX : (∑ i : Fin 5, X i) = 1 :=
    (classMass_sum g w).trans hwtotal
  have hsumz : (∑ i : Fin 5, z i) = e :=
    classMass_sum g (fun u => if bad u then w u else 0)
  have hsumy : (∑ i : Fin 5, y i) = 1-e := by
    have h : (∑ i : Fin 5, X i) =
        (∑ i : Fin 5, y i) + (∑ i : Fin 5, z i) := by
      simp_rw [hsplit]
      exact Finset.sum_add_distrib
    linarith only [h, hsumX, hsumz]
  have hz (i : Fin 5) : 0 ≤ z i := by
    apply classMass_nonneg
    intro u
    split_ifs <;> simp_all
  have hreb := reassigned_bounds y z e hsumy hind hz hsumz he
  have hX : ∀ i, (9 : ℝ)/50 ≤ X i ∧ X i ≤ 6/25 := by
    intro i
    rw [hsplit i]
    exact (hreb.2.1 i).2
  have hpair : ∀ i,
      (9 : ℝ)/25 ≤ X i + X (i+2) ∧ X i + X (i+2) ≤ 21/50 := by
    intro i
    rw [hsplit i, hsplit (i+2)]
    exact hreb.2.2 i
  have hgood : ∀ i : Fin 5,
      (9 : ℝ)/50 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i :=
    fun i => (hreb.2.1 i).1
  have henergy := classEnergy_bounds R g w hw
  have hdefect : illegal E ≤ missing X E / 9 := by
    have h := class_illegal_le_missing_ninth R g w bad hw hsym htri hlegal hgood he
    change (∑ i : Fin 5, ∑ j : Fin 5,
        if ¬ cycleAdj i j then E i j else 0) ≤
      (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
        X i * X j - E i j else 0) / 9 at h
    have hie (i j : Fin 5) :
        (if ¬ cycleAdj i j then E i j else 0) =
          (if cycAdj i j then 0 else E i j) := by
      by_cases ha : cycleAdj i j
      · have ha' : cycAdj i j := ha
        simp [ha, ha']
      · have ha' : ¬ cycAdj i j := ha
        simp [ha, ha']
    simp_rw [hie] at h
    simpa only [illegal, missing, cycAdj, cycleAdj] using h
  obtain ⟨a, ha, hamass, hacost⟩ := exists_class_half X E hsumX hX hpair
    (fun i j => (henergy i j).1)
    (fun i j hij => (henergy i j).2) hdefect
  refine ⟨fun u => w u * a (g u), ?_, ?_, ?_⟩
  · intro u
    constructor
    · exact mul_nonneg (hw u) (ha (g u)).1
    · calc
        w u * a (g u) ≤ w u * 1 :=
          mul_le_mul_of_nonneg_left (ha (g u)).2 (hw u)
        _ = w u := mul_one _
  · rw [← lift_class_mass g w a]
    exact hamass
  · rw [← lift_class_cost R g w a]
    exact hacost

/-- Public collar endpoint using only the original independent-set mass
hypothesis and a supplied total C5 coloring legal at every good incidence. -/
theorem exists_half_of_deleted_c5
    (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) → (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ)/50) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if R u v then f u * f v else 0) ≤ 1/25 := by
  apply exists_half_of_deleted_c5_coloring R g w bad hw hwtotal hsym htri hlegal
  · exact goodClassMass_pair_le_two_fifths R g w bad hlegal hind
  · exact he


end MathFleetC5Deletion

namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def Q {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * f y else 0

lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤
      (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) =
      f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1
      simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2
        simp only [δ, if_neg h1, ite_true]
        ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x *
          (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V),
          (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by
          simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]
      nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      linarith
  nlinarith

theorem bounded_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w f : V → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ w x) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      (∑ x, g x) = (∑ x, f x) ∧ Q G g ≤ Q G f ∧
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ w x) →
      ∃ k : V → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ w x) ∧
        (∑ x, k x) = (∑ x, g x) ∧ Q G k ≤ Q G g ∧
        (Finset.univ.filter (fun x : V => 0 < k x ∧ k x < w x)).card ≤ 1 by
    exact h _ f (le_refl _) hf
  intro m
  induction m with
  | zero =>
    intro g hcard hg
    exact ⟨g, hg, rfl, le_refl _, by omega⟩
  | succ m ih =>
    intro g hcard hg
    let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
    by_cases hsmall : F.card ≤ 1
    · exact ⟨g, hg, rfl, le_refl _, hsmall⟩
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤
              (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases le_total
          (∑ y : V, if G.Adj a y then g y else 0)
          (∑ y : V, if G.Adj b y then g y else 0) with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (w u - g u) (g v)
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hv.1
      have ht : 0 ≤ t := le_of_lt ht_pos
      let g' : V → ℝ := fun x =>
        if x = u then g u + t else if x = v then g v - t else g x
      have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ w x := by
        intro x
        by_cases h1 : x = u
        · subst x
          simp only [g', ite_true]
          have hle : t ≤ w u - g u := min_le_left _ _
          constructor <;> linarith [(hg u).1, (hg u).2]
        · by_cases h2 : x = v
          · subst x
            simp only [g', if_neg h1, ite_true]
            have hle : t ≤ g v := min_le_right _ _
            constructor <;> linarith [(hg v).1, (hg v).2]
          · simp only [g', if_neg h1, if_neg h2]
            exact hg x
      have hsum : (∑ x : V, g' x) = (∑ x : V, g x) := by
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) =
              ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hquad : Q G g' ≤ Q G g := by
        simpa only [Q, g'] using quad_shift_le G g u v huv t ht hdeg
      have hFsub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < w x) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst x
            exact huF
          · by_cases h2 : x = v
            · subst x
              exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (w u - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have hmem : u ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact huF
            have hlt := (Finset.mem_filter.mp hmem).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt
            linarith
          · have hmem : v ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact hvF
            have hgt := (Finset.mem_filter.mp hmem).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt
            linarith
      have hcard_lt : (Finset.univ.filter
          (fun x : V => 0 < g' x ∧ g' x < w x)).card < F.card :=
        Finset.card_lt_card hFsub
      dsimp only [F] at hcard_lt
      obtain ⟨k, hk, hksum, hkquad, hkcard⟩ := ih g' (by omega) hg'
      exact ⟨k, hk, hksum.trans hsum, le_trans hkquad hquad, hkcard⟩

theorem one_partial_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (w g : V → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ w x)
    (hsum : (∑ x, g x) = 1 / 2)
    (hcard : (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) = g := by
  classical
  let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
  obtain ⟨j, hjcover⟩ : ∃ j : V, ∀ z ∈ F, z = j := by
    by_cases hF : F.Nonempty
    · obtain ⟨j, hj⟩ := hF
      refine ⟨j, ?_⟩
      intro z hz
      by_contra hne
      have hbig : 1 < F.card := Finset.one_lt_card.mpr ⟨z, hz, j, hj, hne⟩
      dsimp only [F] at hbig
      omega
    · refine ⟨Classical.arbitrary V, ?_⟩
      intro z hz
      exact (hF ⟨z, hz⟩).elim
  let I := Finset.univ.filter (fun z : V => g z = w z ∧ z ≠ j)
  have hj : j ∉ I := by simp [I]
  have hIg : ∀ z ∈ I, g z = w z := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2.1
  have hzero : ∀ z : V, z ∉ I → z ≠ j → g z = 0 := by
    intro z hz hzj
    have hne : g z ≠ w z := by
      intro he
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hzj⟩)
    by_cases hpos : 0 < g z
    · have hlt : g z < w z := by
        rcases lt_or_eq_of_le (hg z).2 with hlt | he
        · exact hlt
        · exact (hne he).elim
      exact (hzj (hjcover z (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpos, hlt⟩))).elim
    · exact le_antisymm (le_of_not_gt hpos) (hg z).1
  have hsupport : (∑ z ∈ insert j I, g z) = (∑ z : V, g z) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z hzuniv hz
    have hz' : z ≠ j ∧ z ∉ I := by
      simpa only [Finset.mem_insert, not_or] using hz
    exact hzero z hz'.2 hz'.1
  have hsplit : (∑ z : V, g z) = g j + (∑ z ∈ I, w z) := by
    rw [← hsupport, Finset.sum_insert hj]
    congr 1
    exact Finset.sum_congr rfl hIg
  have hres : 1 / 2 - (∑ z ∈ I, w z) = g j := by
    linarith only [hsum, hsplit]
  have hmass : (∑ z ∈ I, w z) ≤ 1 / 2 := by
    linarith only [hsum, hsplit, (hg j).1]
  refine ⟨I, j, hj, hmass, ?_, ?_⟩
  · rw [hres]
    exact (hg j).2
  · funext z
    by_cases hz : z ∈ I
    · simp only [if_pos hz]
      exact (hIg z hz).symm
    · by_cases hzj : z = j
      · subst z
        simp only [if_neg hj, ite_true, hres]
      · simp only [if_neg hz, if_neg hzj]
        exact (hzero z hz hzj).symm

theorem half_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      Q G (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) ≤ Q G s := by
  classical
  obtain ⟨g, hg, hgsum, hgquad, hgcard⟩ := bounded_round G w s hs
  obtain ⟨I, j, hj, hI, hp, heq⟩ :=
    one_partial_to_mask w g hg (hgsum.trans hmass) hgcard
  refine ⟨I, j, hj, hI, hp, ?_⟩
  simpa only [heq] using hgquad

end MathFleetFractionalRounding


-- Append after the verified fractional-rounding helpers and C5DeletionCombined.
namespace MathFleetC5Deletion
open scoped BigOperators

theorem deleted_c5_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hlegal : ∀ u v, G.Adj u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ)/50) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ u ∈ I, w u) ≤ 1/2 ∧
      1/2 - (∑ u ∈ I, w u) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun u => if u ∈ I then w u else if u = j then
          1/2 - (∑ v ∈ I, w v) else 0) ≤ 1 := by
  classical
  obtain ⟨f, hf, hmass, hcost⟩ := exists_half_of_deleted_c5 G.Adj g w bad
    hw hwtotal (fun u v => ⟨fun h => h.symm, fun h => h.symm⟩)
    (fun u v z huv huz hvz => hTF u v z huv hvz huz)
    hlegal hind he
  obtain ⟨I, j, hj, hI, hp, hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask G w f hf hmass
  refine ⟨I, j, hj, hI, hp, ?_⟩
  have hc : MathFleetFractionalRounding.Q G f ≤ (1 : ℝ)/25 := hcost
  nlinarith only [hc, hQ]

end MathFleetC5Deletion

-- Append after C5DeletionCombined.lean.  This file defines its own canonical
-- Vega relation, definitionally equal to MathFleetVegaStructure.adj.
namespace MathFleetC5DeletionVega
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance


theorem adj_symmetric : ∀ u v : V, adj u v ↔ adj v u := by decide

theorem adj_triangle_free :
    ∀ u v z : V, adj u v → adj u z → adj v z → False := by decide

structure CollarColoring where
  good : Finset V
  label : V → Fin 5
  legal : ∀ u v : V, adj u v → (u ∈ good ∨ v ∈ good) →
    MathFleetC5Deletion.cycleAdj (label u) (label v)

/-- Every record contains its own finite, kernel-computed legality proof.
No enumeration completeness premise is used by the collar theorem. -/
def collarColorings : Fin 103 → CollarColoring := ![
  -- good support mask 879
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 1] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 891
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 3] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 951
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 4, 1] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 957
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 1, 1] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 1005
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 0, 0, 2, 2, 4, 1, 1] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 1754
  { good := {Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![2, 0, 3, 3, 1, 1, 4, 2] ![1, 2, 3, 4, 2, 3, 2, 1],
    legal := by decide },
  -- good support mask 1902
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 1] ![4, 3, 2, 1, 3, 0, 3, 2],
    legal := by decide },
  -- good support mask 1914
  { good := {Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 3] ![4, 3, 2, 1, 3, 0, 3, 2],
    legal := by decide },
  -- good support mask 1980
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 1, 1] ![4, 3, 2, 1, 3, 0, 3, 2],
    legal := by decide },
  -- good support mask 2028
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![3, 0, 0, 2, 2, 4, 1, 1] ![4, 3, 2, 1, 3, 0, 3, 2],
    legal := by decide },
  -- good support mask 2415
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 3, 3, 1, 4, 4, 2, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2427
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 3, 3, 1, 4, 4, 2, 0] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2487
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 1, 1, 4, 4, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2493
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 1, 1, 4, 2, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2541
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 3, 3, 1, 1, 4, 2, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2550
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 3, 1, 4, 4, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 3286
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 3, 1, 4, 4, 2] ![4, 2, 3, 4, 0, 3, 2, 0],
    legal := by decide },
  -- good support mask 3794
  { good := {Sum.inl 1, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 3, 1, 1, 4, 2] ![1, 2, 3, 4, 0, 3, 2, 3],
    legal := by decide },
  -- good support mask 3942
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 0, 3, 1, 1, 4, 4] ![1, 2, 3, 4, 0, 0, 2, 3],
    legal := by decide },
  -- good support mask 3954
  { good := {Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 0, 3, 1, 1, 4, 2] ![1, 2, 3, 4, 0, 0, 2, 3],
    legal := by decide },
  -- good support mask 4068
  { good := {Sum.inl 2, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 0, 3, 3, 1, 4, 4] ![1, 2, 3, 4, 0, 0, 2, 3],
    legal := by decide },
  -- good support mask 4719
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 0, 0, 3, 1, 1, 4, 4] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4731
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 0, 0, 3, 1, 1, 4, 2] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4791
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 2, 0, 3, 3, 1, 1, 4] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4797
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 2, 0, 3, 3, 1, 4, 4] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4827
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 0, 3, 3, 1, 1, 4, 2] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4845
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 0, 0, 3, 3, 1, 4, 4] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 6255
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 1] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 6267
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 3] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 6327
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 4, 1] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 6333
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 1, 1] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 6381
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 0, 0, 2, 2, 4, 1, 1] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 7247
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 2, 2, 0, 3, 3, 1, 1] ![3, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7319
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 4, 2, 0, 0, 3, 3, 1] ![3, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7325
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 4, 2, 0, 0, 3, 1, 1] ![3, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7373
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 2, 2, 0, 0, 3, 1, 1] ![3, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7827
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 4, 2, 0, 0, 0, 3, 1] ![0, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7833
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 4, 2, 0, 0, 0, 1, 1] ![0, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7881
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 2, 2, 0, 0, 0, 1, 1] ![0, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 8662
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 5},
    label := Sum.elim ![0, 0, 3, 3, 1, 4, 4, 2] ![4, 0, 3, 4, 2, 3, 0, 2],
    legal := by decide },
  -- good support mask 9039
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 5},
    label := Sum.elim ![4, 2, 2, 0, 3, 3, 1, 1] ![3, 4, 0, 3, 1, 2, 2, 3],
    legal := by decide },
  -- good support mask 9111
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 5},
    label := Sum.elim ![4, 4, 2, 0, 0, 3, 3, 1] ![3, 4, 0, 3, 1, 2, 2, 3],
    legal := by decide },
  -- good support mask 9117
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 5},
    label := Sum.elim ![4, 4, 2, 0, 0, 3, 1, 1] ![3, 4, 0, 3, 1, 2, 2, 3],
    legal := by decide },
  -- good support mask 9165
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 5},
    label := Sum.elim ![4, 2, 2, 0, 0, 3, 1, 1] ![3, 4, 0, 3, 1, 2, 2, 3],
    legal := by decide },
  -- good support mask 9438
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 5},
    label := Sum.elim ![2, 0, 3, 3, 1, 4, 4, 2] ![4, 2, 3, 4, 2, 3, 2, 2],
    legal := by decide },
  -- good support mask 10062
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5},
    label := Sum.elim ![2, 4, 4, 1, 3, 3, 0, 0] ![3, 2, 1, 0, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 10140
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5},
    label := Sum.elim ![2, 2, 4, 1, 1, 3, 0, 0] ![3, 2, 1, 0, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 10188
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5},
    label := Sum.elim ![2, 4, 4, 1, 1, 3, 0, 0] ![3, 2, 1, 0, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 12506
  { good := {Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![2, 0, 3, 3, 1, 1, 4, 2] ![4, 2, 3, 1, 2, 3, 1, 2],
    legal := by decide },
  -- good support mask 12754
  { good := {Sum.inl 1, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![0, 0, 3, 3, 1, 1, 4, 2] ![4, 0, 3, 1, 2, 3, 3, 2],
    legal := by decide },
  -- good support mask 13203
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![1, 1, 3, 0, 0, 0, 2, 4] ![2, 1, 0, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 13209
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![1, 1, 3, 0, 0, 0, 4, 4] ![2, 1, 0, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 13257
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![1, 3, 3, 0, 0, 0, 4, 4] ![2, 1, 0, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 14446
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 1] ![1, 3, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14458
  { good := {Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 3] ![1, 3, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14524
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 1, 1] ![1, 3, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14572
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 0, 0, 2, 2, 4, 1, 1] ![1, 3, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14694
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![0, 0, 0, 2, 4, 4, 1, 1] ![1, 0, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14706
  { good := {Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![0, 0, 0, 2, 4, 4, 1, 3] ![1, 0, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14820
  { good := {Sum.inl 2, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![0, 0, 0, 2, 2, 4, 1, 1] ![1, 0, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 15438
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 1, 1, 4, 2, 2, 0, 0] ![0, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 15516
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 3, 1, 4, 4, 2, 0, 0] ![0, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 15564
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 1, 1, 4, 4, 2, 0, 0] ![0, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 20294
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 3, 1, 1, 4, 4] ![1, 2, 3, 4, 3, 0, 2, 3],
    legal := by decide },
  -- good support mask 20420
  { good := {Sum.inl 2, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 3, 3, 1, 4, 4] ![1, 2, 3, 4, 3, 0, 2, 3],
    legal := by decide },
  -- good support mask 24216
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 6},
    label := Sum.elim ![4, 4, 2, 0, 0, 0, 1, 1] ![2, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 24264
  { good := {Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 6},
    label := Sum.elim ![4, 2, 2, 0, 0, 0, 1, 1] ![2, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 26438
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![2, 4, 4, 1, 3, 3, 0, 0] ![3, 2, 1, 0, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 26564
  { good := {Sum.inl 2, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![2, 4, 4, 1, 1, 3, 0, 0] ![3, 2, 1, 0, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 29479
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 2, 2] ![2, 1, 2, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 29491
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 2, 4] ![2, 1, 2, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 29497
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 4, 4] ![2, 1, 2, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 31015
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 1, 1] ![1, 0, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 31027
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 1, 3] ![1, 0, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 31033
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 3, 3] ![1, 0, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 31896
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![3, 3, 1, 4, 4, 2, 0, 0] ![3, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 31944
  { good := {Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![3, 1, 1, 4, 4, 2, 0, 0] ![3, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 36647
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 4, 4] ![1, 2, 3, 4, 0, 2, 2, 3],
    legal := by decide },
  -- good support mask 36659
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 4, 2] ![1, 2, 3, 4, 0, 2, 2, 3],
    legal := by decide },
  -- good support mask 36665
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 2, 2] ![1, 2, 3, 4, 0, 2, 2, 3],
    legal := by decide },
  -- good support mask 40487
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 3, 3] ![0, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 40499
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 3, 1] ![0, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 40505
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 1, 1] ![0, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 42904
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![2, 2, 4, 1, 1, 1, 0, 0] ![3, 2, 1, 2, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 42952
  { good := {Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![2, 4, 4, 1, 1, 1, 0, 0] ![3, 2, 1, 2, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 45976
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![1, 1, 3, 0, 0, 0, 4, 4] ![2, 1, 0, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 46024
  { good := {Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![1, 3, 3, 0, 0, 0, 4, 4] ![2, 1, 0, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 47430
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 6, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 2, 4, 4, 1, 1] ![1, 2, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 47556
  { good := {Sum.inl 2, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 2, 2, 4, 1, 1] ![1, 2, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 48198
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 6, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 4, 2, 2, 0, 0] ![0, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 48324
  { good := {Sum.inl 2, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 4, 4, 2, 0, 0] ![0, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 52999
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 4, 4] ![1, 2, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 55096
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 4, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 1, 1] ![2, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 56583
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 4, 4] ![1, 2, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 56888
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 1, 1] ![2, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 59328
  { good := {Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![2, 4, 4, 1, 1, 1, 0, 0] ![3, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 60167
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 3, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 1, 1] ![1, 2, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 61120
  { good := {Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 1, 1, 1, 0, 0] ![3, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 62264
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 4, 4] ![2, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 62912
  { good := {Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 2, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![2, 4, 4, 4, 4, 2, 0, 0] ![3, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 63751
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 1, 1] ![1, 2, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 64056
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 4, 4] ![2, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 64704
  { good := {Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 4, 4, 2, 0, 0] ![3, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide }
]

theorem catalog_fractional_half
    (k : Fin 103) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (htotal : (∑ u : V, w u) = 1)
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ adj u v) → (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (he : (∑ u : V, if u ∉ (collarColorings k).good then w u else 0) ≤ (1 : ℝ)/50) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if adj u v then f u * f v else 0) ≤ 1/25 := by
  classical
  apply MathFleetC5Deletion.exists_half_of_deleted_c5 adj
    (collarColorings k).label w (fun u => u ∉ (collarColorings k).good)
    hw htotal adj_symmetric adj_triangle_free
  · intro u v hR hgood
    apply (collarColorings k).legal u v hR
    simpa only [not_not] using hgood
  · exact hind
  · exact he

end MathFleetC5DeletionVega
