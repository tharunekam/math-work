import ErdosFirstMomentLinear
import Mathlib.Topology.Order.OrderClosed

namespace Erdos77FirstMoment

open Filter Erdos77Bounds
open scoped Topology

/-- The canonical finite kth roots lie strictly above the classical
endpoint at every k≥16. Their possible limiting equality with sqrt 2
is a separate question. -/
theorem sqrt_two_lt_normalized_of_sixteen {k : ℕ} (large : 16≤k) :
    Real.sqrt 2<normalizedRamseyRoot k := by
  have positive : 0<k := by omega
  have cast : (16:ℝ)≤k := by exact_mod_cast large
  have one : (1:ℝ)≤(k:ℝ)/16 := by linarith
  have ratio:=one.trans_lt (ratio_ge_linear (k:=k) (by omega))
  have power : (Real.sqrt 2)^k<(SimpleGraph.diagonalRamsey k:ℝ) := by
    simpa only [one_mul] using (lt_div_iff₀ (by positivity : (0:ℝ)<(Real.sqrt 2)^k)).mp ratio
  have kr : (0:ℝ)<k := by exact_mod_cast positive
  calc
    Real.sqrt 2=((Real.sqrt 2)^k)^(1/(k:ℝ)) := by
      rw [one_div,Real.pow_rpow_inv_natCast (Real.sqrt_nonneg _) positive.ne']
    _ < normalizedRamseyRoot k := Real.rpow_lt_rpow (by positivity) power (by positivity)

/-- This applies to every subsequence carried to infinity, including
those that converge only after taking another subsequence. -/
theorem subsequential_limit_bounds {f : ℕ→ℕ} {L : ℝ} (hf : Tendsto f atTop atTop)
    (limit : Tendsto (fun n=>normalizedRamseyRoot (f n)) atTop (𝓝 L)) :
    L∈Set.Icc (Real.sqrt 2) 4 := by
  constructor
  · apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=Real.sqrt 2)) limit
    filter_upwards [hf.eventually (eventually_ge_atTop 16)] with n hn
    exact (sqrt_two_lt_normalized_of_sixteen hn).le
  · exact le_of_tendsto' limit (fun n=>(normalizedRamseyRoot_mem_Icc (f n)).2)

/-- The entire pinned root sequence admits a subsequential limit
inside the sharpened classical interval. -/
theorem exists_subsequential_limit_between_sqrt_two_and_four :
    ∃L∈Set.Icc (Real.sqrt 2) 4,∃f : ℕ→ℕ,
      StrictMono f ∧ Tendsto (fun n=>normalizedRamseyRoot (f n)) atTop (𝓝 L) := by
  obtain ⟨L,_,f,hf,limit⟩:=normalizedRamseyRoot_subsequence_compact id
  exact ⟨L,subsequential_limit_bounds hf.tendsto_atTop limit,f,hf,limit⟩

end Erdos77FirstMoment

#print axioms Erdos77FirstMoment.sqrt_two_lt_normalized_of_sixteen
#print axioms Erdos77FirstMoment.subsequential_limit_bounds
#print axioms Erdos77FirstMoment.exists_subsequential_limit_between_sqrt_two_and_four
