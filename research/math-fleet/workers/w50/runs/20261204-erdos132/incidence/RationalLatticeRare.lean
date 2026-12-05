import GaussianLatticeRare

namespace Erdos132.GaussianLatticeRare

open Finset Erdos132.DiameterArc
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Every finite planar set with rational coordinates determines at least
the base-two logarithm of its cardinality many rare distances. -/
theorem rational_coordinates (A : Finset Plane) (coord : Plane → ℚ × ℚ)
    (coordinates : ∀ x ∈ A, ((coord x).1 : ℝ)=x 0 ∧ ((coord x).2 : ℝ)=x 1) :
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
    <;> ring
  let val (q : ℚ) : ℤ := if h : q ∈ Q then (lift q h).choose else 0
  have spec (q : ℚ) (hq : q ∈ Q) : (val q : ℝ)=(T : ℝ)*(q : ℝ) := by
    simpa only [val,dif_pos hq] using (lift q hq).choose_spec
  let site (x : Plane) : GaussianDyadic.Site := (val (coord x).1,val (coord x).2)
  have xs (x : Plane) (hx : x ∈ A) : ((site x).1 : ℝ)=(T : ℝ)*x 0 := by
    change (val (coord x).1 : ℝ)=_
    rw [spec _ (mem_union_left _ (mem_image_of_mem _ hx)),(coordinates x hx).1]
  have ys (x : Plane) (hx : x ∈ A) : ((site x).2 : ℝ)=(T : ℝ)*x 1 := by
    change (val (coord x).2 : ℝ)=_
    rw [spec _ (mem_union_right _ (mem_image_of_mem _ hx)),(coordinates x hx).2]
  have pos : 0 < (T : ℝ) := by exact_mod_cast positive
  apply of_scaled_integral_distances A site ((T : ℝ)^2) (sq_pos_of_pos pos)
  intro x hx y hy
  have de : (dist x y)^2=(x 0-y 0)^2+(x 1-y 1)^2 := PlanarGram.sqDist_coords x y
  rw [de]
  simp only [GaussianDyadic.normSq,Int.cast_add,Int.cast_pow,Int.cast_sub,xs x hx,xs y hy,
    ys x hx,ys y hy]
  ring

end Erdos132.GaussianLatticeRare

#print axioms Erdos132.GaussianLatticeRare.rational_coordinates
