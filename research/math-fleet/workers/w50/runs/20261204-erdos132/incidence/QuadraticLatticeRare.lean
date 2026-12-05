import DyadicRare
import QuadraticDyadic
import GaussianDyadic

namespace Erdos132.QuadraticDyadic

open Finset Erdos132.PlanarGram Erdos132.GaussianDyadic
open OMA.S_erdos_132 (rareDistances)

/-- Every squared distance is represented by one common scaling of the
rectangular integral form x² + (4c+1)y². -/
theorem rare_of_scaled_form (c : ℤ) (A : Finset Plane) (site : Plane → Site)
    (scale : ℝ) (positive : 0 < scale)
    (model : ∀ x ∈ A, ∀ y ∈ A,
      ((((site x).1-(site y).1)^2+(4*c+1)*((site x).2-(site y).2)^2 : ℤ) : ℝ)
        = scale*(dist x y)^2) : A.card ≤ 2^(rareDistances A).card := by
  apply DyadicRare.card_le_two_pow_rare_of_bipartite_blocks A
    (fun d => padicValInt 2 ⌊scale*d^2⌋) (fun k x => address k (site x))
    (fun k x => bitAt k (site x))
  intro x hx y hy ne k
  let a := (site x).1-(site y).1
  let b := (site x).2-(site y).2
  have metric : ((a^2+(4*c+1)*b^2 : ℤ) : ℝ)=scale*(dist x y)^2 := model x hx y hy
  have nz : a^2+(4*c+1)*b^2≠0 := by
    intro zero
    rw [zero,Int.cast_zero] at metric
    exact (mul_pos positive (sq_pos_of_pos (dist_pos.mpr ne))).ne' metric.symm
  have plain : a^2+b^2≠0 := by
    intro zero
    have za : a=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    have zb : b=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    exact nz (by simp [za,zb])
  rw [←metric,Int.floor_intCast,weighted_grade c a b nz plain]
  exact grade_iff k (site x) (site y) plain

end Erdos132.QuadraticDyadic

#print axioms Erdos132.QuadraticDyadic.rare_of_scaled_form
