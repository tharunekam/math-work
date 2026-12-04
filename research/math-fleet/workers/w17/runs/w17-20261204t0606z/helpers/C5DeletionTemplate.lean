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
