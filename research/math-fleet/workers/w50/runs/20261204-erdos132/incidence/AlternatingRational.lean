import AlternatingPlane
import Mathlib.Tactic.LinearCombination

namespace Erdos132.AlternatingDyadic

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Rational marks that realize every squared distance up to a positive common
scale force logarithmically many canonical rare distances. -/
theorem of_scaled_rational_distances (u v : ℤ) (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (scale : ℝ) (positiveScale : 0 < scale)
    (model : ∀ x ∈ A, ∀ y ∈ A,
      (2*(u:ℝ)+1)*(((coord x).1 : ℝ) - ((coord y).1 : ℝ))^2 +
      (2*(2*(v:ℝ)+1))*(((coord x).2 : ℝ) - ((coord y).2 : ℝ))^2 = scale * (dist x y)^2) :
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
  let site (x : Plane) : Site := (val (coord x).1,val (coord x).2)
  have xs (x : Plane) (hx : x ∈ A) : ((site x).1 : ℝ) = (T : ℝ) * ((coord x).1 : ℝ) :=
    spec _ (mem_union_left _ (mem_image_of_mem _ hx))
  have ys (x : Plane) (hx : x ∈ A) : ((site x).2 : ℝ) = (T : ℝ) * ((coord x).2 : ℝ) :=
    spec _ (mem_union_right _ (mem_image_of_mem _ hx))
  have pos : 0 < (T : ℝ) := by exact_mod_cast positive
  apply rare_of_scaled_form u v A site ((T : ℝ)^2 * scale)
    (mul_pos (sq_pos_of_pos pos) positiveScale)
  intro x hx y hy
  simp only [form, Int.cast_ofNat, Int.cast_one, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_sub, xs x hx, xs y hy,
    ys x hx, ys y hy]
  linear_combination (T : ℝ)^2 * model x hx y hy

/-- A rational squared-distance model whose second diagonal coefficient lies
in an odd-valuation rational square class. The displayed factorization avoids
choosing integer numerators and denominators for the determinant in the interface. -/
theorem odd_square_class (u v : ℤ) (factor : ℚ) (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (delta scale : ℝ) (pos : 0 < scale) (unit_pos : 0 < 2*(u:ℝ)+1)
    (class_eq : (2*(u:ℝ)+1)*delta = 2*(2*(v:ℝ)+1)*(factor:ℝ)^2)
    (model : ∀ x ∈ A, ∀ y ∈ A,
      (((coord x).1:ℝ)-((coord y).1:ℝ))^2 + delta*(((coord x).2:ℝ)-((coord y).2:ℝ))^2 =
      scale*(dist x y)^2) : A.card ≤ 2^(rareDistances A).card := by
  apply of_scaled_rational_distances u v A (fun x => ((coord x).1, factor*(coord x).2))
    ((2*(u:ℝ)+1)*scale) (mul_pos unit_pos pos)
  intro x hx y hy
  simp only [Rat.cast_mul]
  linear_combination (2*(u:ℝ)+1)*model x hx y hy - (((coord x).2:ℝ)-((coord y).2:ℝ))^2*class_eq

/-- Arbitrary finite subsets of rational rectangular grids of vertical aspect
whose square is twice an odd integer, allowing a translated origin. -/
theorem rectangular_coordinates (v : ℤ) (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (ox oy aspect : ℝ) (ratio : aspect^2=2*(2*(v:ℝ)+1))
    (coordinates : ∀ x ∈ A, x 0=ox+((coord x).1:ℝ) ∧ x 1=oy+aspect*((coord x).2:ℝ)) :
    A.card ≤ 2^(rareDistances A).card := by
  apply of_scaled_rational_distances 0 v A coord 1 zero_lt_one
  intro x hx y hy
  have metric : (dist x y)^2 = (x 0-y 0)^2+(x 1-y 1)^2 := sqDist_coords x y
  rw [metric,(coordinates x hx).1,(coordinates x hx).2,(coordinates y hy).1,(coordinates y hy).2]
  push_cast
  linear_combination -(((coord x).2:ℝ)-((coord y).2:ℝ))^2 * ratio

end Erdos132.AlternatingDyadic

#print axioms Erdos132.AlternatingDyadic.of_scaled_rational_distances

#print axioms Erdos132.AlternatingDyadic.rectangular_coordinates

#print axioms Erdos132.AlternatingDyadic.odd_square_class
