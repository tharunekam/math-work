import AlternatingDyadic
import DyadicRare

namespace Erdos132.AlternatingDyadic

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- The logarithmic bound for a planar configuration with a common scaled
integral squared-distance model whose diagonal coefficients have opposite parity of 2-adic order. -/
theorem rare_of_scaled_form (u v : ℤ) (A : Finset Plane) (site : Plane → Site)
    (scale : ℝ) (positive : 0 < scale)
    (model : ∀ x ∈ A, ∀ y ∈ A, (form u v (site x) (site y) : ℝ) = scale*(dist x y)^2) :
    A.card ≤ 2^(rareDistances A).card := by
  apply DyadicRare.card_le_two_pow_rare_of_bipartite_blocks A
    (fun d => padicValInt 2 ⌊scale*d^2⌋) (fun k x => address k (site x))
    (fun k x => bitAt k (site x))
  intro x hx y hy ne k
  have metric := model x hx y hy
  have nz : form u v (site x) (site y) ≠ 0 := by
    intro zero
    rw [zero, Int.cast_zero] at metric
    exact (mul_pos positive (sq_pos_of_pos (dist_pos.mpr ne))).ne' metric.symm
  rw [←metric,Int.floor_intCast]
  exact grade_iff k u v (site x) (site y) nz

end Erdos132.AlternatingDyadic

#print axioms Erdos132.AlternatingDyadic.rare_of_scaled_form
