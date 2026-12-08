import OriginalPlanarAnalyticFloorPower
import UniformOriginalPlanarHost
import Mathlib.NumberTheory.Bertrand

namespace E138Regularity.PhysicalProbeSampling
open E138Regularity.Higher
open scoped BigOperators

theorem polynomial_original_taylor_horizon (m : ℕ) :
    HasNaturalPolynomialBound (fun U => originalTaylorHorizon m U) := by
  by_cases z : m=0
  · subst m
    simpa only [originalTaylorHorizon,if_pos rfl] using natural_polynomial_bound_const 1
  let L := fun U : ℕ => 8*U
  have hl : HasNaturalPolynomialBound L := (natural_polynomial_bound_const 8).mul natural_polynomial_bound_id
  have hw := ((natural_polynomial_bound_const (16*m^2)).mul hl).mul hl
  have hb := (natural_polynomial_bound_const (2^100*(m+1))).mul hw
  simpa only [originalTaylorHorizon,if_neg z,L] using (((hb.pow (m+1)).pow 64).pow (m+1))

theorem polynomial_original_planar_inner_host (δ : ℝ) :
    HasNaturalPolynomialBound (originalPlanarInnerHost δ) := by
  let C := originalPlanarDriftFactor δ
  let η := δ^3/196608
  let N := ⌈8192/δ^3⌉₊
  let U := uniformFreimanRank η (originalPlanarIterations η)
  let R := max 1 ((N:ℝ)*(U:ℝ))
  let ρ := min 1 (η/(8*max 1 (U:ℝ)))
  exact (natural_polynomial_bound_const (12*originalPlanarMinimumSide δ)).max
    ((natural_polynomial_bound_const ((4*C)^2)).max
      (polynomial_original_planar_analytic_floor R ρ (zero_lt_one.trans_le (le_max_left _ _))))

theorem polynomial_original_auxiliary_prime (δ : ℝ) :
    HasNaturalPolynomialBound (originalPlanarAuxiliaryPrime δ) := by
  have base := (natural_polynomial_bound_const 2).mul
    ((polynomial_original_planar_inner_host δ).add (natural_polynomial_bound_const 1))
  apply base.of_le
  intro B
  let h := originalPlanarInnerHost δ B
  obtain ⟨p,hp,near,small⟩ := Nat.exists_prime_lt_and_le_two_mul (h+1) (by omega)
  have least : originalPlanarAuxiliaryPrime δ B≤p := Nat.find_min' _ ⟨by omega,hp⟩
  exact least.trans small

theorem polynomial_original_planar_outer_host (η : ℝ) (m : ℕ) :
    HasNaturalPolynomialBound (originalPlanarOuterHost η m) := by
  let J := fun l : ℕ => l/12
  let Q := fun l => 64*J l
  let M := fun l => (Q l)^m*J l
  let T := fun l => 128*M l*J l*(Q l)^m
  let K := fun l => originalTaylorHorizon m (T l)
  let Z := fun l => max (K l*M l) (((Q l)^m*K l)*J l)
  let U := uniformFreimanRank η (originalPlanarIterations η)
  let R := max 1 (((m+1:ℕ):ℝ)*(U:ℝ))
  let ρ := min 1 (η/(8*max 1 (U:ℝ)))
  have hj : HasNaturalPolynomialBound J := natural_polynomial_bound_id.of_le (fun l => Nat.div_le_self l 12)
  have hq : HasNaturalPolynomialBound Q := (natural_polynomial_bound_const 64).mul hj
  have hm : HasNaturalPolynomialBound M := (hq.pow m).mul hj
  have ht : HasNaturalPolynomialBound T := (((natural_polynomial_bound_const 128).mul hm).mul hj).mul (hq.pow m)
  have hk : HasNaturalPolynomialBound K := (polynomial_original_taylor_horizon m).comp ht
  have hz : HasNaturalPolynomialBound Z := (hk.mul hm).max ((((hq.pow m).mul hk).mul hj))
  have ha := (polynomial_original_planar_analytic_floor R ρ (zero_lt_one.trans_le (le_max_left _ _))).comp hz
  have one := natural_polynomial_bound_const 1
  exact ((natural_polynomial_bound_const 2).mul hj).max
    ((natural_polynomial_bound_const ((4*96)^2)).max (((hq.pow m).add one).max ((hk.add one).max ha)))

/-- Supremizing over every admissible genuine dictionary and choosing
the actual rebasing prime preserve polynomial dependence on the requested
original physical side, uniformly over all sufficiently large hosts. -/
theorem polynomial_entire_original_planar_host (η radius : ℝ) :
    HasNaturalPolynomialBound (entireOriginalPlanarOuterHost η radius) := by
  apply finite_sum_natural_polynomial_bound
  intro m _
  exact (polynomial_original_planar_outer_host η m).comp (polynomial_original_auxiliary_prime η)

end E138Regularity.PhysicalProbeSampling
