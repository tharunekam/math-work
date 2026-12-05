import QuadraticLatticeRare
import Mathlib.Tactic.LinearCombination

namespace Erdos132.QuadraticDyadic

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Extend the integral weighted Gaussian theorem to rational coordinates
by clearing the single finite set of denominators in both site labels. -/
theorem of_rational_marks (c : ℤ) (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (scale : ℝ) (positiveScale : 0 < scale)
    (model : ∀ x ∈ A, ∀ y ∈ A,
      (((coord x).1 : ℝ)-((coord y).1 : ℝ))^2+
      (4*(c : ℝ)+1)*(((coord x).2 : ℝ)-((coord y).2 : ℝ))^2 = scale*(dist x y)^2) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let Q := (A.image fun x => (coord x).1) ∪ (A.image fun x => (coord x).2)
  let T := ∏ q ∈ Q, q.den
  have positive : 0 < T := Finset.prod_pos (fun q _ => q.den_pos)
  have lift (q : ℚ) (hq : q ∈ Q) : ∃ z : ℤ, (z : ℝ)=(T : ℝ)*(q : ℝ) := by
    have div : q.den ∣ T := dvd_prod_of_mem Rat.den hq
    obtain ⟨m,hm⟩ := div
    refine ⟨q.num*(m : ℤ),?_⟩
    rw [Rat.cast_def,hm]
    push_cast
    have nz : (q.den : ℝ)≠0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    field_simp [nz]
  let val (q : ℚ) : ℤ := if h : q ∈ Q then (lift q h).choose else 0
  have spec (q : ℚ) (hq : q ∈ Q) : (val q : ℝ)=(T : ℝ)*(q : ℝ) := by
    simpa only [val,dif_pos hq] using (lift q hq).choose_spec
  let site (x : Plane) : GaussianDyadic.Site := (val (coord x).1,val (coord x).2)
  have xs (x : Plane) (hx : x ∈ A) : ((site x).1 : ℝ) = (T : ℝ) * ((coord x).1 : ℝ) :=
    spec _ (mem_union_left _ (mem_image_of_mem _ hx))
  have ys (x : Plane) (hx : x ∈ A) : ((site x).2 : ℝ) = (T : ℝ) * ((coord x).2 : ℝ) :=
    spec _ (mem_union_right _ (mem_image_of_mem _ hx))
  have pos : 0 < (T : ℝ) := by exact_mod_cast positive
  apply rare_of_scaled_form c A site ((T : ℝ)^2*scale)
    (mul_pos (sq_pos_of_pos pos) positiveScale)
  intro x hx y hy
  simp only [Int.cast_ofNat, Int.cast_one, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_sub,
    xs x hx, xs y hy, ys x hx, ys y hy]
  linear_combination (T : ℝ)^2*model x hx y hy

/-- Absorb a rational square in the second diagonal coefficient. -/
theorem one_mod_four_square (c : ℤ) (factor : ℚ) (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (delta scale : ℝ) (pos : 0 < scale) (repr : delta = (4*(c : ℝ)+1)*(factor : ℝ)^2)
    (model : ∀ x ∈ A, ∀ y ∈ A,
      (((coord x).1 : ℝ)-((coord y).1 : ℝ))^2+
      delta*(((coord x).2 : ℝ)-((coord y).2 : ℝ))^2 = scale*(dist x y)^2) :
    A.card ≤ 2^(rareDistances A).card := by
  apply of_rational_marks c A (fun x => ((coord x).1,factor*(coord x).2)) scale pos
  intro x hx y hy
  simp only [Rat.cast_mul]
  linear_combination model x hx y hy -
    (((coord x).2 : ℝ)-((coord y).2 : ℝ))^2*repr

end Erdos132.QuadraticDyadic

#print axioms Erdos132.QuadraticDyadic.of_rational_marks
#print axioms Erdos132.QuadraticDyadic.one_mod_four_square
