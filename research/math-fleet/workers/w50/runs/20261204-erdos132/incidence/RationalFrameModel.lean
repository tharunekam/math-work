import GaussianLatticeRare
import Mathlib.Tactic.LinearCombination

namespace Erdos132.GaussianLatticeRare

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Rational marks that realize every squared distance up to a positive common
scale force logarithmically many canonical rare distances. -/
theorem of_scaled_rational_distances (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (scale : ℝ) (positiveScale : 0 < scale)
    (model : ∀ x ∈ A, ∀ y ∈ A,
      (((coord x).1 : ℝ) - ((coord y).1 : ℝ))^2 +
      (((coord x).2 : ℝ) - ((coord y).2 : ℝ))^2 = scale * (dist x y)^2) :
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
  apply of_scaled_integral_distances A site ((T : ℝ)^2 * scale)
    (mul_pos (sq_pos_of_pos pos) positiveScale)
  intro x hx y hy
  simp only [GaussianDyadic.normSq, Int.cast_add, Int.cast_pow, Int.cast_sub, xs x hx, xs y hy,
    ys x hx, ys y hy]
  linear_combination (T : ℝ)^2 * model x hx y hy

end Erdos132.GaussianLatticeRare

#print axioms Erdos132.GaussianLatticeRare.of_scaled_rational_distances
