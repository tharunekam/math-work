import IntrinsicGramConclusion
import QuadraticRationalMarks
import RationalOneModFour

namespace Erdos132.IntrinsicGramAnchors

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- Use the square class of the actual two-by-two Gram determinant, with no
rationality assumption on the original horizontal or vertical coordinates. -/
theorem of_one_mod_four_gram_table (A : Finset Plane) (o u v : Plane)
    (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A) (L : ℝ) (pos : 0 < L)
    (q : Plane → Plane → ℚ)
    (table : ∀ x ∈ A, ∀ y ∈ A, L*(q x y : ℝ) = sqDist x y)
    (c : ℤ) (t : ℚ) (nz : gramDeterminant (q u o) (q v o) (q u v) ≠ 0)
    (repr : gramDeterminant (q u o) (q v o) (q u v) = (4*(c : ℚ)+1)*t^2) :
    A.card ≤ 2^(rareDistances A).card := by
  let D := discriminant (q u o) (q v o) (q u v)
  have dn : D ≠ 0 := by
    dsimp [D]
    rw [discriminant_eq_four_gram]
    exact mul_ne_zero (by norm_num) nz
  obtain ⟨ap,dp⟩ := positive_coefficients o u v L _ _ _ pos
    (table u hu o ho) (table v hv o ho) (table u hu v hv) dn
  have represented : D = (4*(c : ℚ)+1)*(2*t)^2 := by
    dsimp [D]
    rw [discriminant_eq_four_gram,repr]
    ring
  obtain ⟨site,model⟩ := table_model A o u v ho hu hv L pos q table
  apply QuadraticDyadic.one_mod_four_square c (2*t) A site (D : ℝ)
    (4*(q u o : ℝ)*(D : ℝ)/L) (div_pos (mul_pos (mul_pos (by norm_num) ap) dp) pos) _ model
  exact_mod_cast represented

/-- An intrinsic dyadic test for the even-valuation branch, using the actual
normalized squared lengths of three edges of an occupied triangle. -/
theorem rare_of_even_unit_gram (A : Finset Plane) (o u v : Plane) (ho : o ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (L : ℝ) (pos : 0 < L)
    (rational : ∀ x ∈ A, ∀ y ∈ A, ∃ r : ℚ, L*(r : ℝ) = sqDist x y)
    (even : Even (padicValRat 2 (gramDeterminant (distanceLabel L u o) (distanceLabel L v o)
      (distanceLabel L u v))))
    (residue : RationalOneModFour.UnitOneModFour (gramDeterminant (distanceLabel L u o)
      (distanceLabel L v o) (distanceLabel L u v))) : A.card ≤ 2^(rareDistances A).card := by
  obtain ⟨c,t,repr⟩ := RationalOneModFour.represents even residue
  exact of_one_mod_four_gram_table A o u v ho hu hv L pos (distanceLabel L)
    (fun x hx y hy => distanceLabel_spec L x y (rational x hx y hy)) c t
    (RationalOneModFour.nonzero_of_residue residue) repr

def SupportsDyadicBound (G : ℚ) : Prop :=
  Odd (padicValRat 2 G) ∨ (Even (padicValRat 2 G) ∧ RationalOneModFour.UnitOneModFour G)

/-- Combine the two dyadic sufficient conditions on the anchor Gram determinant.
The only data about the configuration are normalized Euclidean distances. -/
theorem rare_of_dyadic_gram (A : Finset Plane) (o u v : Plane) (ho : o ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (L : ℝ) (pos : 0 < L)
    (rational : ∀ x ∈ A, ∀ y ∈ A, ∃ r : ℚ, L*(r : ℝ) = sqDist x y)
    (allowed : SupportsDyadicBound (gramDeterminant (distanceLabel L u o) (distanceLabel L v o)
      (distanceLabel L u v))) :
    A.card ≤ 2^(rareDistances A).card := by
  rcases allowed with odd | ⟨even,residue⟩
  · exact rare_of_odd_gram A o u v ho hu hv L pos rational odd
  · exact rare_of_even_unit_gram A o u v ho hu hv L pos rational even residue

end Erdos132.IntrinsicGramAnchors

#print axioms Erdos132.IntrinsicGramAnchors.of_one_mod_four_gram_table
#print axioms Erdos132.IntrinsicGramAnchors.rare_of_even_unit_gram
#print axioms Erdos132.IntrinsicGramAnchors.rare_of_dyadic_gram
