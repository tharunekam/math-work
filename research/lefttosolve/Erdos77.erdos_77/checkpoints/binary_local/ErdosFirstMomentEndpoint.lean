import ErdosFirstMomentAnalytic
import Mathlib.Analysis.SpecificLimits.Normed

namespace Erdos77FirstMoment

open Filter Erdos77Bounds
open scoped Topology

/-- Actual Ramsey order measured against the full linear-exponential scale. -/
noncomputable def ramseyPrefactor (k : ℕ) : ℝ :=
  (SimpleGraph.diagonalRamsey k:ℝ)/((k:ℝ)*(Real.sqrt 2)^k)

private theorem root_power {k : ℕ} (pos : 0<k) :
    (normalizedRamseyRoot k)^k=(SimpleGraph.diagonalRamsey k:ℝ) := by
  have kn : (k:ℝ)≠0 := by exact_mod_cast pos.ne'
  change ((SimpleGraph.diagonalRamsey k:ℝ)^(1/(k:ℝ)))^k=_
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _),one_div,
    inv_mul_cancel₀ kn,Real.rpow_one]

/-- If the lower accumulation endpoint improves strictly on the first-moment
base, then the actual Ramsey prefactor tends to positive infinity. -/
theorem prefactor_diverges_of_strict_endpoint
    (gap : Real.sqrt 2<liminf normalizedRamseyRoot atTop) :
    Tendsto ramseyPrefactor atTop atTop := by
  obtain ⟨b,qb,upper⟩ := exists_between gap
  let q := Real.sqrt 2
  have qpos : 0<q := by dsimp [q];positivity
  have bp : 0<b := qpos.trans qb
  have geom0 : 0≤q/b := div_nonneg qpos.le bp.le
  have geom1 : q/b<1 := (div_lt_one bp).mpr qb
  have lb : (atTop : Filter ℕ).IsBoundedUnder (·≥·) normalizedRamseyRoot :=
    isBoundedUnder_of ⟨1,fun n => (normalizedRamseyRoot_mem_Icc n).1⟩
  have big := eventually_lt_of_lt_liminf upper lb
  apply tendsto_atTop.mpr
  intro C
  have cp : 0<(abs C)+1 := by linarith [abs_nonneg C]
  have small : ∀ᶠ k : ℕ in atTop,(k:ℝ)*(q/b)^k<1/((abs C)+1) := by
    simpa only [pow_one] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 1 geom0 geom1).eventually
        (eventually_lt_nhds (div_pos one_pos cp))
  filter_upwards [small,big,eventually_ge_atTop 1] with k hk root kpos
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have rising : b^k≤(SimpleGraph.diagonalRamsey k:ℝ) :=
    (pow_le_pow_left₀ bp.le root.le _).trans_eq (root_power kpos)
  have key : ((abs C)+1)*((k:ℝ)*q^k)/b^k<1 := calc
    _ = ((k:ℝ)*(q/b)^k)*((abs C)+1) := by rw [div_pow];ring
    _ < _ := (lt_div_iff₀ cp).mp hk
  have cut : ((abs C)+1)*((k:ℝ)*q^k)<b^k := by
    simpa only [one_mul] using (div_lt_iff₀ (pow_pos bp k)).mp key
  change C≤(SimpleGraph.diagonalRamsey k:ℝ)/((k:ℝ)*q^k)
  apply (le_div_iff₀ (mul_pos kp (pow_pos qpos k))).mpr
  exact (mul_le_mul_of_nonneg_right (show C≤(abs C)+1 by linarith [le_abs_self C])
    (mul_pos kp (pow_pos qpos k)).le).trans (cut.le.trans rising)

/-- A finite upper prefactor recurring at arbitrarily large indices forces
the lower canonical Ramsey-root endpoint to be exactly sqrt(2). -/
theorem endpoint_eq_of_frequent_prefactor_bound {C : ℝ}
    (repeatBound : ∃ᶠ k : ℕ in atTop,ramseyPrefactor k≤C) :
    liminf normalizedRamseyRoot atTop=Real.sqrt 2 := by
  apply le_antisymm _ sqrt_two_le_ramsey_liminf
  by_contra! gap
  have diverges := prefactor_diverges_of_strict_endpoint gap
  have above : ∀ᶠ k : ℕ in atTop,C<ramseyPrefactor k :=
    diverges.eventually (eventually_gt_atTop C)
  exact repeatBound (above.mono (fun _ h => not_le_of_gt h))

end Erdos77FirstMoment

#print axioms Erdos77FirstMoment.prefactor_diverges_of_strict_endpoint
#print axioms Erdos77FirstMoment.endpoint_eq_of_frequent_prefactor_bound
