import RamseyInverseSection
import ClusterInterval

namespace Erdos77Inverse

open Filter Erdos77RamseyDrift
open scoped Topology

/-- No inverse logarithmic cluster point is outside the original
Ramsey logarithm's limiting interval. -/
theorem inverse_log_within_original {x : ℝ} (cluster : MapClusterPt x atTop inverseLog) :
    x∈Set.Icc (liminf normalizedLog atTop) (limsup normalizedLog atTop) :=by
  let l:=liminf normalizedLog atTop
  let u:=limsup normalizedLog atTop
  have up : (atTop:Filter ℕ).IsBoundedUnder (·≤·) normalizedLog:=
    isBoundedUnder_of ⟨Real.log 4,normalizedLog_le_log_four⟩
  have dn : (atTop:Filter ℕ).IsBoundedUnder (·≥·) normalizedLog:=
    isBoundedUnder_of ⟨0,normalizedLog_nonneg⟩
  have eventuallyLow (y : ℝ) (hy : y<l) : ∀ᶠ k in atTop,y<normalizedLog k:=
    (le_liminf_iff up.isCoboundedUnder_ge dn).mp le_rfl y hy
  have eventuallyHigh (y : ℝ) (hy : u<y) : ∀ᶠ k in atTop,normalizedLog k<y:=
    (limsup_le_iff dn.isCoboundedUnder_le up).mp le_rfl y hy
  have flow : Tendsto (fun N=>guaranteed N+1) atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    filter_upwards [guaranteed_tendsto.eventually (eventually_ge_atTop b)] with N h
    omega
  have positive:=guaranteed_tendsto.eventually (eventually_ge_atTop 1)
  constructor
  · by_contra! below
    change x<l at below
    obtain ⟨m,xm,ml⟩:=exists_between below
    have tail : ∀ᶠ N : ℕ in atTop,inverseLog N∈Set.Ici m:=by
      filter_upwards [guaranteed_tendsto.eventually (eventuallyLow m ml),positive] with N hm hp
      exact hm.le.trans (forward_sandwich hp).1
    exact (not_lt_of_ge (isClosed_Ici.mem_of_mapClusterPt cluster tail)) xm
  · by_contra! above
    change u<x at above
    obtain ⟨m,um,mx⟩:=exists_between above
    let e:=(x-m)/2
    have ep : 0<e:=by dsimp [e];linarith
    have van : Tendsto (fun N : ℕ=>Real.log 4/(guaranteed N:ℝ)) atTop (𝓝 0):=
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp guaranteed_tendsto
    have tail : ∀ᶠ N : ℕ in atTop,inverseLog N∈Set.Iic (m+e):=by
      filter_upwards [flow.eventually (eventuallyHigh m um),van.eventually (eventually_lt_nhds ep),positive]
        with N hm he hp
      exact (forward_sandwich hp).2.trans (add_le_add hm.le he.le)
    have cut : x≤m+e:=isClosed_Iic.mem_of_mapClusterPt cluster tail
    dsimp [e] at cut
    linarith

theorem inverse_log_cluster_iff {x : ℝ} :
    MapClusterPt x atTop inverseLog ↔ MapClusterPt x atTop normalizedLog :=by
  constructor
  · intro h
    have mem:=inverse_log_within_original h
    have original:=Erdos77Cluster.clusterSet_eq_Icc normalizedLog
      ⟨0,normalizedLog_nonneg⟩ ⟨Real.log 4,normalizedLog_le_log_four⟩ eventually_small_log_drop
    rw [←original] at mem
    exact mem
  · intro h
    apply MapClusterPt.of_comp diagonal_tendsto
    have eqn : inverseLog ∘ SimpleGraph.diagonalRamsey=normalizedLog:=by
      funext k
      simp only [Function.comp_def,inverseLog,guaranteed_at_threshold,normalizedLog]
    rwa [eqn]

/-- The inverse graph thresholds have exactly the same cluster values
as the original Ramsey roots even when neither sequence converges. -/
theorem inverse_root_cluster_iff {x : ℝ} :
    MapClusterPt x atTop inverseRoot ↔ MapClusterPt x atTop normalizedRoot :=by
  constructor
  · intro hc
    have one : 1≤x:=isClosed_Ici.mem_of_mapClusterPt hc (Filter.Eventually.of_forall inverseRoot_at_least_one)
    have pos : 0<x:=lt_of_lt_of_le zero_lt_one one
    have logc:=MapClusterPt.continuousAt_comp (Real.continuousAt_log pos.ne') hc
    have logs : Real.log ∘ inverseRoot=inverseLog:=by
      funext N
      simp only [Function.comp_def,inverseRoot_eq_exp,Real.log_exp]
    rw [logs] at logc
    have z:=MapClusterPt.continuousAt_comp Real.continuous_exp.continuousAt
      (inverse_log_cluster_iff.mp logc)
    have ex : Real.exp ∘ normalizedLog=normalizedRoot:=
      funext (fun n=>(normalizedRoot_eq_exp n).symm)
    rwa [Real.exp_log pos,ex] at z
  · exact original_cluster_in_inverse

end Erdos77Inverse

#print axioms Erdos77Inverse.inverse_log_within_original
#print axioms Erdos77Inverse.inverse_log_cluster_iff
#print axioms Erdos77Inverse.inverse_root_cluster_iff
