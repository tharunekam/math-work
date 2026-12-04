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

namespace MathFleetC5Deletion
noncomputable section
open scoped BigOperators

theorem fraction_complement (X : C → ℝ)
    (hsum : (∑ j, X j) = 1) (hpos : ∀ j, 0 < X j) (i : C) :
    fraction X i false + fraction X (i+4) true = 1 := by
  rw [sum_fin5] at hsum
  fin_cases i
  · change ((1:ℝ)/2-X 0-X 2)/X 3 + ((1:ℝ)/2-X 4-X 1)/X 3 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 3))).mpr
    linarith only [hsum]
  · change ((1:ℝ)/2-X 1-X 3)/X 4 + ((1:ℝ)/2-X 0-X 2)/X 4 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 4))).mpr
    linarith only [hsum]
  · change ((1:ℝ)/2-X 2-X 4)/X 0 + ((1:ℝ)/2-X 1-X 3)/X 0 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 0))).mpr
    linarith only [hsum]
  · change ((1:ℝ)/2-X 3-X 0)/X 1 + ((1:ℝ)/2-X 2-X 4)/X 1 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 1))).mpr
    linarith only [hsum]
  · change ((1:ℝ)/2-X 4-X 1)/X 2 + ((1:ℝ)/2-X 3-X 0)/X 2 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 2))).mpr
    linarith only [hsum]

theorem reassigned_triplet_bound (y z : C → ℝ) (e : ℝ)
    (hy : (∑ i, y i) = 1-e)
    (hind : ∀ i, y i+y (i+2) ≤ (2:ℝ)/5)
    (hz : ∀ i, 0 ≤ z i) (hsz : (∑ i, z i) = e)
    (he : e ≤ (1:ℝ)/40) (i : C) (b : Bool) :
    3*((y i+z i)+(y (i+2)+z (i+2)))+
      (y (pivot i b)+z (pivot i b)) ≤ (3:ℝ)/2 := by
  have hyu := (good_mass_bounds y e hy hind (pivot i b)).2
  have hyp := hind i
  have hzpart : 3*(z i+z (i+2))+z (pivot i b) ≤ 3*e := by
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    have h4 := hz 4
    rw [sum_fin5] at hsz
    fin_cases i <;> cases b
    · change 3*(z 0+z 2)+z 3 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 0+z 2)+z 4 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 1+z 3)+z 4 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 1+z 3)+z 0 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 2+z 4)+z 0 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 2+z 4)+z 1 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 3+z 0)+z 1 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 3+z 0)+z 2 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 4+z 1)+z 2 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 4+z 1)+z 3 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
  linarith only [hyu,hyp,hzpart,he]

theorem fraction_bounds_fortieth (X y z : C → ℝ) (e : ℝ)
    (hsplit : ∀ i, X i=y i+z i)
    (hy : (∑ i, y i) = 1-e)
    (hind : ∀ i, y i+y (i+2) ≤ (2:ℝ)/5)
    (hz : ∀ i, 0 ≤ z i) (hsz : (∑ i, z i) = e)
    (he : e ≤ (1:ℝ)/40) :
    (∀ i, 0 < X i) ∧ (∀ i b, (1:ℝ)/3 ≤ fraction X i b ∧
      fraction X i b ≤ (2:ℝ)/3) := by
  have hpos (i : C) : 0 < X i := by
    have hl := (good_mass_bounds y e hy hind i).1
    rw [hsplit]
    linarith only [hl,hz i,he]
  have hsumX : (∑ i, X i) = 1 := by
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib,hy,hsz]
    ring
  have hlo (i : C) (b : Bool) : (1:ℝ)/3 ≤ fraction X i b := by
    have ht := reassigned_triplet_bound y z e hy hind hz hsz he i b
    have ht' : 3*(X i+X (i+2))+X (pivot i b) ≤ (3:ℝ)/2 := by
      simpa only [hsplit] using ht
    unfold fraction residual
    apply (le_div_iff₀ (hpos (pivot i b))).mpr
    linarith only [ht']
  refine ⟨hpos, ?_⟩
  intro i b
  constructor
  · exact hlo i b
  · cases b with
    | false =>
        have hc := fraction_complement X hsumX hpos i
        linarith only [hc,hlo (i+4) true]
    | true =>
        have hi : (i+1)+4 = i := by fin_cases i <;> decide
        have hc := fraction_complement X hsumX hpos (i+1)
        rw [hi] at hc
        linarith only [hc,hlo (i+1) false]

theorem pairMean_illegal_fortieth (lam : C → Bool → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 2/3)
    (hcomp : ∀ i, lam i false+lam (i+4) true = 1)
    (x y : C) (h : ¬ cycAdj x y) : pairMean lam x y ≤ 7/15 := by
  have hsq (i : C) (b : Bool) : (lam i b)^2 ≤ (2:ℝ)/3*lam i b := by
    have h := hlam i b
    have hp := mul_nonneg (show 0 ≤ lam i b by linarith only [h.1])
      (sub_nonneg.mpr h.2)
    nlinarith only [hp]
  have hc0 : lam 0 false+lam 4 true = 1 := hcomp 0
  have hs0f := hsq 0 false
  have hs0t := hsq 0 true
  have hc1 : lam 1 false+lam 0 true = 1 := hcomp 1
  have hs1f := hsq 1 false
  have hs1t := hsq 1 true
  have hc2 : lam 2 false+lam 1 true = 1 := hcomp 2
  have hs2f := hsq 2 false
  have hs2t := hsq 2 true
  have hc3 : lam 3 false+lam 2 true = 1 := hcomp 3
  have hs3f := hsq 3 false
  have hs3t := hsq 3 true
  have hc4 : lam 4 false+lam 3 true = 1 := hcomp 4
  have hs4f := hsq 4 false
  have hs4t := hsq 4 true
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
    nlinarith only [h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, h4f, h4t, hc0,hc1,hc2,hc3,hc4,hs0f,hs0t,hs1f,hs1t,hs2f,hs2t,hs3f,hs3t,hs4f,hs4t]

theorem class_mean_comparison_fortieth (lam : C → Bool → ℝ) (X : C → ℝ)
    (E : C → C → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 2/3)
    (hcomp : ∀ i, lam i false+lam (i+4) true = 1)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y) :
    mean10 (classCost lam E) ≤ mean10 (classCost lam (template X)) -
      (1/15) * missing X E + (7/15) * illegal E := by
  have hp (x y : C) :
      pairMean lam x y * E x y ≤ pairMean lam x y * template X x y -
        (1/15) * (if cycAdj x y then X x * X y - E x y else 0) +
        (7/15) * (if cycAdj x y then 0 else E x y) := by
    by_cases h : cycAdj x y
    · have hμ := pairMean_legal lam (fun i b => ⟨(hlam i b).1, by linarith only [(hlam i b).2]⟩) x y h
      have hd := sub_nonneg.mpr (hcap x y h)
      have hm := mul_nonneg (sub_nonneg.mpr hμ) hd
      simp only [template, if_pos h, mul_zero, add_zero]
      nlinarith only [hm]
    · have hμ := pairMean_illegal_fortieth lam hlam hcomp x y h
      have hm := mul_le_mul_of_nonneg_right hμ (hE x y)
      simpa only [template, if_neg h, mul_zero, sub_zero, zero_add] using hm
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset C)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset C)) => hp x y))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [mean_classCost, mean_classCost]
  exact h

theorem exists_class_half_fortieth (X : C → ℝ) (E : C → C → ℝ)
    (hsum : (∑ j, X j) = 1)
    (hpos : ∀ j, 0 < X j)
    (hlam : ∀ i b, (1:ℝ)/3 ≤ fraction X i b ∧ fraction X i b ≤ (2:ℝ)/3)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y)
    (hdefect : illegal E ≤ missing X E / 7) :
    ∃ a : C → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) ∧
      (∑ j, a j * X j) = 1/2 ∧
      (∑ x, ∑ y, a x * a y * E x y) ≤ 1/25 := by
  have hcmp := class_mean_comparison_fortieth (fraction X) X E hlam
    (fraction_complement X hsum hpos) hE hcap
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
  exact ⟨coeff (fraction X) i b, fun j => coeff_bounds _ (fun i b => ⟨(hlam i b).1, by linarith only [(hlam i b).2]⟩) i j b,
    half_mass X hpos i b, h⟩

end
end MathFleetC5Deletion

namespace MathFleetC5Deletion
open scoped BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem charge_constant_one_fortieth
    (I D e L : ℝ)
    (he : e ≤ (1 : ℝ) / 40) (hL : 0 ≤ L)
    (hcharge : ((7 : ℝ) / 40) * I ≤ 2 * e * L)
    (hmissing : 2 * L ≤ D) :
    I ≤ D / 7 := by
  have hsmall : 2 * e * L ≤ L / 20 := by nlinarith
  nlinarith

section FortiethVertex
variable (R : V → V → Prop) [DecidableRel R]
variable (g : V → Fin 5) (w : V → ℝ)
variable (bad : V → Prop) [DecidablePred bad]

theorem ordered_illegal_le_missing_seventh
    (hw : ∀ u, 0 ≤ w u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hy : ∀ j : Fin 5,
      (7 : ℝ) / 40 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w j)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 40) :
    (∑ u : V, ∑ v : V,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) ≤
    (∑ u : V, ∑ v : V,
      if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0) / 7 := by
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
  have hc := finite_charge_bound Finset.univ wB l K ((7 : ℝ) / 40)
    (fun u hu => hwB u) (fun u hu => hl u)
    (fun u hu v hv h =>
      illegal_pair_charge R g G w (fun z hz => hw z)
        ((7 : ℝ) / 40) hy htri u v h.1 h.2)
  rw [hI] at hc
  have hc' : ((7 : ℝ) / 40) * I ≤ 2 * e * L := by
    simpa only [e, L] using hc
  have he' : e ≤ (1 : ℝ) / 40 := he
  change I ≤ D / 7
  exact charge_constant_one_fortieth I D e L he' hLn hc' hmissing

end FortiethVertex

theorem class_illegal_le_missing_seventh
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hy : ∀ j : Fin 5,
      (7 : ℝ) / 40 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w j)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 40) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      if ¬ cycleAdj i j then classEnergy R g w i j else 0) ≤
    (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
      classMass g w i * classMass g w j - classEnergy R g w i j else 0) / 7 := by
  rw [class_illegal_identity, class_missing_identity]
  exact ordered_illegal_le_missing_seventh R g w bad hw hsym htri hlegal hy he

theorem exists_half_of_deleted_c5_coloring_fortieth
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
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 40) :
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
  have hfb := fraction_bounds_fortieth X y z e hsplit hsumy hind hz hsumz he
  have hgood : ∀ i : Fin 5,
      (7 : ℝ)/40 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i := by
    intro i
    have h := (good_mass_bounds y e hsumy hind i).1
    change (7:ℝ)/40 ≤ y i
    linarith only [h,he]
  have henergy := classEnergy_bounds R g w hw
  have hdefect : illegal E ≤ missing X E / 7 := by
    have h := class_illegal_le_missing_seventh R g w bad hw hsym htri hlegal hgood he
    change (∑ i : Fin 5, ∑ j : Fin 5,
        if ¬ cycleAdj i j then E i j else 0) ≤
      (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
        X i * X j - E i j else 0) / 7 at h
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
  obtain ⟨a, ha, hamass, hacost⟩ := exists_class_half_fortieth X E hsumX hfb.1 hfb.2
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

theorem exists_half_of_deleted_c5_fortieth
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
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ)/40) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if R u v then f u * f v else 0) ≤ 1/25 := by
  apply exists_half_of_deleted_c5_coloring_fortieth R g w bad hw hwtotal hsym htri hlegal
  · exact goodClassMass_pair_le_two_fifths R g w bad hlegal hind
  · exact he

end MathFleetC5Deletion
