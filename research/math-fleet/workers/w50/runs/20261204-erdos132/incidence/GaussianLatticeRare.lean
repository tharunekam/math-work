import DyadicRare
import GaussianDyadic
import PlanarGram

namespace Erdos132.GaussianLatticeRare

open Finset Erdos132.DiameterArc Erdos132.GaussianDyadic
open OMA.S_erdos_132 (rareDistances)

/-- A Gaussian-integer model preserving the equality pattern of distances
gives the logarithmic lower bound, without a height or diameter hypothesis. -/
theorem of_model (A : Finset Plane) (site : Plane → Site) (square : ℝ → ℤ)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, x≠y → normSq (site x) (site y)≠0)
    (models : ∀ x ∈ A, ∀ y ∈ A, square (dist x y)=normSq (site x) (site y)) :
    A.card ≤ 2^(rareDistances A).card := by
  apply DyadicRare.card_le_two_pow_rare_of_bipartite_blocks A
    (fun d => padicValInt 2 (square d)) (fun k x => address k (site x))
    (fun k x => bitAt k (site x))
  intro x hx y hy ne k
  rw [models x hx y hy]
  exact grade_iff k (site x) (site y) (distinct x hx y hy ne)

/-- The logarithmic bound for planar sets with a common Euclidean scaling
of Gaussian-integer squared distances. This includes every similarity of
a rational planar configuration. -/
theorem of_scaled_integral_distances (A : Finset Plane) (site : Plane → Site)
    (scale : ℝ) (positive : 0 < scale)
    (coordinates : ∀ x ∈ A, ∀ y ∈ A,
      ((normSq (site x) (site y) : ℤ) : ℝ)=scale*(dist x y)^2) :
    A.card ≤ 2^(rareDistances A).card := by
  apply of_model A site (fun d => ⌊scale*d^2⌋)
  · intro x hx y hy ne hn
    have he := coordinates x hx y hy
    rw [hn,Int.cast_zero] at he
    exact (mul_pos positive (sq_pos_of_pos (dist_pos.mpr ne))).ne' he.symm
  · intro x hx y hy
    rw [← coordinates x hx y hy,Int.floor_intCast]

/-- In an integer lattice configuration, each doubling of the number of
sites forces one more rare distance. -/
theorem integer_coordinates (A : Finset Plane) (site : Plane → Site)
    (coordinates : ∀ x ∈ A, ((site x).1 : ℝ)=x 0 ∧ ((site x).2 : ℝ)=x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  apply of_scaled_integral_distances A site 1 zero_lt_one
  intro x hx y hy
  have de : (dist x y)^2=(x 0-y 0)^2+(x 1-y 1)^2 := PlanarGram.sqDist_coords x y
  rw [one_mul,de]
  simp only [normSq,Int.cast_add,Int.cast_pow,Int.cast_sub,(coordinates x hx).1,
    (coordinates x hx).2,(coordinates y hy).1,(coordinates y hy).2]

end Erdos132.GaussianLatticeRare

#print axioms Erdos132.GaussianLatticeRare.of_model
#print axioms Erdos132.GaussianLatticeRare.of_scaled_integral_distances
#print axioms Erdos132.GaussianLatticeRare.integer_coordinates
