import IntrinsicGramAnchors
import AlternatingRational
import RationalOddSquareClass

namespace Erdos132.IntrinsicGramAnchors

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- Nonzero rational discriminant forces both coefficients to be positive in the plane. -/
theorem positive_coefficients (o u v : Plane) (L : ℝ) (a b c : ℚ) (pos : 0 < L)
    (ea : L*(a : ℝ) = sqDist u o) (eb : L*(b : ℝ) = sqDist v o)
    (ec : L*(c : ℝ) = sqDist u v) (nz : discriminant a b c ≠ 0) :
    0 < (a : ℝ) ∧ 0 < (discriminant a b c : ℝ) := by
  let area := (u 0-o 0)*(v 1-o 1)-(u 1-o 1)*(v 0-o 0)
  have real_area : L^2*(discriminant a b c : ℝ) = 4*area^2 := by
    have h := discriminant_area o u v
    unfold twiceGram at h
    rw [←ea, ←eb, ←ec] at h
    dsimp [discriminant, area]
    push_cast
    linear_combination h
  have nonnegative : 0 ≤ (discriminant a b c : ℝ) := by
    by_contra! neg
    have h := mul_neg_of_pos_of_neg (sq_pos_of_pos pos) neg
    rw [real_area] at h
    nlinarith [sq_nonneg area]
  have strictly : 0 < (discriminant a b c : ℝ) :=
    lt_of_le_of_ne nonnegative (Ne.symm (by exact_mod_cast nz))
  refine ⟨?_, strictly⟩
  have an : 0 ≤ (a : ℝ) := by
    by_contra! n
    have h := mul_neg_of_pos_of_neg pos n
    rw [ea] at h
    exact (sq_nonneg (dist u o)).not_gt h
  apply lt_of_le_of_ne an
  intro az
  dsimp [discriminant] at strictly
  push_cast at strictly
  rw [←az] at strictly
  nlinarith [sq_nonneg ((b : ℝ)-(c : ℝ))]

private theorem rare_of_anchor_model (A : Finset Plane) (o u v : Plane) (L : ℝ) (a b c : ℚ)
    (pos : 0 < L) (ea : L*(a : ℝ) = sqDist u o) (eb : L*(b : ℝ) = sqDist v o)
    (ec : L*(c : ℝ) = sqDist u v) (odd : Odd (padicValRat 2 (discriminant a b c)))
    (site : Plane → ℚ × ℚ)
    (metric : ∀ x ∈ A, ∀ y ∈ A, (((site x).1 : ℝ)-((site y).1 : ℝ))^2 +
      (discriminant a b c : ℝ)*(((site x).2 : ℝ)-((site y).2 : ℝ))^2 =
      (4*(a : ℝ)*(discriminant a b c : ℝ)/L)*(dist x y)^2) :
    A.card ≤ 2^(rareDistances A).card := by
  have nz : discriminant a b c ≠ 0 := by
    intro zero
    rw [zero, padicValRat.zero] at odd
    obtain ⟨k,hk⟩ := odd
    omega
  obtain ⟨ap,dp⟩ := positive_coefficients o u v L a b c pos ea eb ec nz
  obtain ⟨j,k,t,unit,factor⟩ := RationalOddSquareClass.of_odd_value nz odd
  apply AlternatingDyadic.odd_square_class j k t A site (discriminant a b c : ℝ)
    (4*(a : ℝ)*(discriminant a b c : ℝ)/L) (by positivity) (by exact_mod_cast unit) _ metric
  exact_mod_cast factor

/-- Three anchors may be external to the configuration. Rational squared-length
differences at the sites suffice if their normalized Gram determinant has odd 2-adic valuation. -/
theorem of_anchor_marks (A : Finset Plane) (o u v : Plane) (L : ℝ) (a b c : ℚ)
    (mark : Plane → ℚ × ℚ) (pos : 0 < L)
    (ea : L*(a : ℝ) = sqDist u o) (eb : L*(b : ℝ) = sqDist v o) (ec : L*(c : ℝ) = sqDist u v)
    (marks : ∀ p ∈ A, L*((mark p).1 : ℝ) = sqDist p o - sqDist p u ∧
      L*((mark p).2 : ℝ) = sqDist p o - sqDist p v)
    (odd : Odd (padicValRat 2 (discriminant a b c))) : A.card ≤ 2^(rareDistances A).card :=
  rare_of_anchor_model A o u v L a b c pos ea eb ec odd _
    (diagonal_model A o u v L a b c mark pos ea eb ec marks)

theorem of_rational_table (A : Finset Plane) (o u v : Plane) (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (L : ℝ) (pos : 0 < L) (q : Plane → Plane → ℚ)
    (table : ∀ x ∈ A, ∀ y ∈ A, L*(q x y : ℝ) = sqDist x y)
    (odd : Odd (padicValRat 2 (discriminant (q u o) (q v o) (q u v)))) :
    A.card ≤ 2^(rareDistances A).card := by
  obtain ⟨site, metric⟩ := table_model A o u v ho hu hv L pos q table
  exact rare_of_anchor_model A o u v L _ _ _ pos (table u hu o ho) (table v hv o ho)
    (table u hu v hv) odd site metric

/-- Recover the rational label from a squared distance and a common unit of squared length. -/
noncomputable def distanceLabel (L : ℝ) (x y : Plane) : ℚ := by
  classical
  exact if h : ∃ r : ℚ, L*(r : ℝ) = sqDist x y then h.choose else 0

theorem distanceLabel_spec (L : ℝ) (x y : Plane) (h : ∃ r : ℚ, L*(r : ℝ) = sqDist x y) :
    L*(distanceLabel L x y : ℝ) = sqDist x y := by
  classical
  simpa only [distanceLabel, dif_pos h] using h.choose_spec

/-- A sufficient condition stated entirely in squared distances. Common arbitrary
real rescalings are allowed. The last hypothesis only examines three edge lengths. -/
theorem intrinsic (A : Finset Plane) (o u v : Plane) (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (L : ℝ) (pos : 0 < L)
    (rational : ∀ x ∈ A, ∀ y ∈ A, ∃ r : ℚ, L*(r : ℝ) = sqDist x y)
    (odd : Odd (padicValRat 2 (discriminant (distanceLabel L u o) (distanceLabel L v o)
      (distanceLabel L u v)))) : A.card ≤ 2^(rareDistances A).card :=
  of_rational_table A o u v ho hu hv L pos (distanceLabel L)
    (fun x hx y hy => distanceLabel_spec L x y (rational x hx y hy)) odd

theorem of_rational_squared_distances (A : Finset Plane) (o u v : Plane)
    (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (rational : ∀ x ∈ A, ∀ y ∈ A, ∃ r : ℚ, (r : ℝ) = sqDist x y)
    (odd : Odd (padicValRat 2 (discriminant (distanceLabel 1 u o) (distanceLabel 1 v o)
      (distanceLabel 1 u v)))) : A.card ≤ 2^(rareDistances A).card :=
  intrinsic A o u v ho hu hv 1 zero_lt_one (by simpa only [one_mul] using rational) odd

end Erdos132.IntrinsicGramAnchors

#print axioms Erdos132.IntrinsicGramAnchors.positive_coefficients
#print axioms Erdos132.IntrinsicGramAnchors.of_anchor_marks
#print axioms Erdos132.IntrinsicGramAnchors.intrinsic
#print axioms Erdos132.IntrinsicGramAnchors.of_rational_squared_distances
