import RamseyOrderInverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Erdos77Inverse

open Filter Erdos77Bounds Erdos77RamseyDrift
open scoped Topology

noncomputable def inverseLog (N : ℕ) : ℝ :=Real.log (N:ℝ)/(guaranteed N:ℝ)

noncomputable def homogeneousRate (N : ℕ) : ℝ :=(guaranteed N:ℝ)/Real.log (N:ℝ)

theorem forward_sandwich {N : ℕ} (positive : 0<guaranteed N) :
    normalizedLog (guaranteed N)≤ inverseLog N ∧
    inverseLog N≤normalizedLog (guaranteed N+1)+Real.log 4/(guaranteed N:ℝ) :=by
  let h:=guaranteed N
  have hp : (0:ℝ)<h:=by exact_mod_cast positive
  have rleft:=at_guaranteed N
  have nn : 0<N:=positive.trans_le ((le_diagonalRamsey h).trans rleft)
  have rp : (0:ℝ)<SimpleGraph.diagonalRamsey h:=by exact_mod_cast positive.trans_le (le_diagonalRamsey h)
  have ll : Real.log (SimpleGraph.diagonalRamsey h:ℝ)≤Real.log (N:ℝ):=
    Real.log_le_log rp (by exact_mod_cast rleft)
  have rr :=Real.log_le_log (by exact_mod_cast nn : (0:ℝ)<N)
    (show (N:ℝ)≤SimpleGraph.diagonalRamsey (h+1) by exact_mod_cast (next_above N).le)
  constructor
  · exact div_le_div_of_nonneg_right ll hp.le
  · have factor : normalizedLog (h+1)*((h:ℝ)+1)=Real.log (SimpleGraph.diagonalRamsey (h+1):ℝ):=by
      simp only [normalizedLog,Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity : (h:ℝ)+1≠0)]
    change Real.log (N:ℝ)/(h:ℝ)≤normalizedLog (h+1)+Real.log 4/(h:ℝ)
    apply (div_le_iff₀ hp).2
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    nlinarith only [rr,factor,normalizedLog_le_log_four (h+1)]

theorem backward_sandwich {k : ℕ} (kp : 0<k) (big : 2≤SimpleGraph.diagonalRamsey k)
    (pp : 0<guaranteed (SimpleGraph.diagonalRamsey k-1)) :
    inverseLog (SimpleGraph.diagonalRamsey k)≤normalizedLog k ∧
    normalizedLog k≤ inverseLog (SimpleGraph.diagonalRamsey k-1)+
      Real.log 2/(guaranteed (SimpleGraph.diagonalRamsey k-1):ℝ) :=by
  let r:=SimpleGraph.diagonalRamsey k
  let p:=guaranteed (r-1)
  have rb : 2≤r:=big
  have htop : k≤guaranteed r:=index_le_guaranteed.mpr le_rfl
  have hbot : p<k:=by
    apply Nat.lt_of_not_ge
    intro no
    have h : r≤r-1:=index_le_guaranteed.mp no
    omega
  have kl : (0:ℝ)<k:=by exact_mod_cast kp
  have pv : (0:ℝ)<p:=by exact_mod_cast pp
  have positive : (0:ℝ)<(r-1:ℕ):=by exact_mod_cast (show 0<r-1 by omega)
  have logpos : 0≤Real.log (r:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤r by omega))
  constructor
  · have hk : (k:ℝ)≤(guaranteed r:ℝ):=by exact_mod_cast htop
    exact div_le_div_of_nonneg_left logpos kl hk
  · have logupper : Real.log (r:ℝ)≤Real.log ((r-1:ℕ):ℝ)+Real.log 2 :=by
      have h:=Real.log_le_log (by exact_mod_cast (show 0<r by omega): (0:ℝ)<r)
        (show (r:ℝ)≤((r-1:ℕ):ℝ)*2 by exact_mod_cast (show r≤(r-1)*2 by omega))
      simpa only [Real.log_mul positive.ne' (by norm_num : (2:ℝ)≠0)] using h
    calc
      normalizedLog k ≤ Real.log (r:ℝ)/(p:ℝ) :=
        div_le_div_of_nonneg_left logpos pv (by exact_mod_cast hbot.le)
      _ ≤ (Real.log ((r-1:ℕ):ℝ)+Real.log 2)/(p:ℝ) :=div_le_div_of_nonneg_right logupper pv.le
      _ = _ :=add_div _ _ _

/-- No strict-growth assumption on the Ramsey numbers is used. The
two adjacent inverse integer cutoffs handle every possible plateau. -/
theorem log_limit_iff_inverse_log (a : ℝ) :
    Tendsto normalizedLog atTop (𝓝 a) ↔ Tendsto inverseLog atTop (𝓝 a) :=by
  constructor
  · intro h
    have flow : Tendsto (fun N=>guaranteed N+1) atTop atTop:=by
      apply tendsto_atTop.2
      intro b
      filter_upwards [guaranteed_tendsto.eventually (eventually_ge_atTop b)] with N hb
      omega
    have err:= (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp guaranteed_tendsto
    have hi : Tendsto (fun N=>normalizedLog (guaranteed N+1)+Real.log 4/(guaranteed N:ℝ)) atTop (𝓝 a):=by
      simpa only [Function.comp_def,add_zero] using (h.comp flow).add err
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp guaranteed_tendsto) hi
    · filter_upwards [guaranteed_tendsto.eventually (eventually_ge_atTop 1)] with N hn
      exact (forward_sandwich hn).1
    · filter_upwards [guaranteed_tendsto.eventually (eventually_ge_atTop 1)] with N hn
      exact (forward_sandwich hn).2
  · intro h
    have gp : Tendsto (fun k=>guaranteed (SimpleGraph.diagonalRamsey k-1)) atTop atTop:=
      guaranteed_tendsto.comp diagonal_pred_tendsto
    have err:= (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).comp gp
    have upper : Tendsto (fun k=>inverseLog (SimpleGraph.diagonalRamsey k-1)+
        Real.log 2/(guaranteed (SimpleGraph.diagonalRamsey k-1):ℝ)) atTop (𝓝 a):=by
      simpa only [Function.comp_def,add_zero] using (h.comp diagonal_pred_tendsto).add err
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.comp diagonal_tendsto) upper
    · filter_upwards [eventually_ge_atTop 1,diagonal_tendsto.eventually (eventually_ge_atTop 2),
        gp.eventually (eventually_ge_atTop 1)] with k hk hr hp
      exact (backward_sandwich hk hr hp).1
    · filter_upwards [eventually_ge_atTop 1,diagonal_tendsto.eventually (eventually_ge_atTop 2),
        gp.eventually (eventually_ge_atTop 1)] with k hk hr hp
      exact (backward_sandwich hk hr hp).2

/-- Direct inverse extremal-graph reformulation of the original question
at every candidate L>1. Here logarithms are natural. -/
theorem ramsey_limit_iff_extremal_clique_rate {L : ℝ} (large : 1<L) :
    Tendsto (fun k : ℕ=>(SimpleGraph.diagonalRamsey k:ℝ)^(1/(k:ℝ))) atTop (𝓝 L) ↔
    Tendsto homogeneousRate atTop (𝓝 (1/Real.log L)) :=by
  have lp : 0<L:=lt_trans zero_lt_one large
  have lg : 0<Real.log L:=Real.log_pos large
  have formula : normalizedRoot=(fun n=>Real.exp (normalizedLog n)):=funext normalizedRoot_eq_exp
  change Tendsto normalizedRoot atTop (𝓝 L) ↔ _
  constructor
  · intro h
    rw [formula] at h
    have logs : Tendsto normalizedLog atTop (𝓝 (Real.log L)):=by
      simpa only [Real.log_exp] using h.log lp.ne'
    have inv:=((log_limit_iff_inverse_log _).mp logs).inv₀ lg.ne'
    change Tendsto (fun N : ℕ=>(guaranteed N:ℝ)/Real.log (N:ℝ)) atTop (𝓝 (1/Real.log L))
    simpa only [inverseLog,inv_div,one_div] using inv
  · intro h
    have inv:=h.inv₀ (by simpa only [one_div] using inv_ne_zero lg.ne')
    have logs : Tendsto inverseLog atTop (𝓝 (Real.log L)):=by
      change Tendsto (fun N : ℕ=>Real.log (N:ℝ)/(guaranteed N:ℝ)) atTop (𝓝 (Real.log L))
      simpa only [homogeneousRate,inv_div,one_div,inv_inv] using inv
    have actual:=(log_limit_iff_inverse_log _).mpr logs
    rw [formula]
    simpa only [Function.comp_def,Real.exp_log lp] using Real.continuous_exp.continuousAt.tendsto.comp actual

noncomputable def inverseRoot (N : ℕ) : ℝ :=(N:ℝ)^(1/(guaranteed N:ℝ))

theorem inverseRoot_eq_exp (N : ℕ) : inverseRoot N=Real.exp (inverseLog N) :=by
  rcases N.eq_zero_or_pos with rfl|hn
  · have bounded:=at_guaranteed 0
    have lower:=le_diagonalRamsey (guaranteed 0)
    have hz : guaranteed 0=0:=by omega
    simp [inverseRoot,inverseLog,hz]
  · rw [inverseRoot,Real.rpow_def_of_pos (by exact_mod_cast hn : (0:ℝ)<N),inverseLog,
      one_div,div_eq_mul_inv]

theorem inverseRoot_at_least_one (N : ℕ) : 1≤ inverseRoot N :=by
  rw [inverseRoot_eq_exp,←Real.exp_zero]
  apply Real.exp_le_exp.mpr
  rcases N.eq_zero_or_pos with rfl|hn
  · simp [inverseLog]
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤N from hn))) (Nat.cast_nonneg _)

/-- Exact equivalence for every real candidate, including both sides
of the canonical value question before any nontrivial lower bound is used. -/
theorem ramsey_limit_iff_inverse_root (L : ℝ) :
    Tendsto (fun k : ℕ=>(SimpleGraph.diagonalRamsey k:ℝ)^(1/(k:ℝ))) atTop (𝓝 L) ↔
    Tendsto inverseRoot atTop (𝓝 L) :=by
  have rf : normalizedRoot=(fun k=>Real.exp (normalizedLog k)):=funext normalizedRoot_eq_exp
  have gf : inverseRoot=(fun N=>Real.exp (inverseLog N)):=funext inverseRoot_eq_exp
  change Tendsto normalizedRoot atTop (𝓝 L) ↔ _
  constructor
  · intro h
    have one : 1≤L:=ge_of_tendsto h (Filter.Eventually.of_forall fun k=>(normalizedRoot_mem_Icc k).1)
    have pos : 0<L:=lt_of_lt_of_le zero_lt_one one
    rw [rf] at h
    have orig : Tendsto normalizedLog atTop (𝓝 (Real.log L)):=by
      simpa only [Real.log_exp] using h.log pos.ne'
    rw [gf]
    simpa only [Function.comp_def,Real.exp_log pos] using
      Real.continuous_exp.continuousAt.tendsto.comp ((log_limit_iff_inverse_log _).mp orig)
  · intro h
    have one : 1≤L:=ge_of_tendsto h (Filter.Eventually.of_forall inverseRoot_at_least_one)
    have pos : 0<L:=lt_of_lt_of_le zero_lt_one one
    rw [gf] at h
    have orig : Tendsto inverseLog atTop (𝓝 (Real.log L)):=by
      simpa only [Real.log_exp] using h.log pos.ne'
    rw [rf]
    simpa only [Function.comp_def,Real.exp_log pos] using
      Real.continuous_exp.continuousAt.tendsto.comp ((log_limit_iff_inverse_log _).mpr orig)

end Erdos77Inverse

#print axioms Erdos77Inverse.inverseRoot_eq_exp
#print axioms Erdos77Inverse.ramsey_limit_iff_inverse_root
#print axioms Erdos77Inverse.forward_sandwich
#print axioms Erdos77Inverse.backward_sandwich
#print axioms Erdos77Inverse.log_limit_iff_inverse_log
#print axioms Erdos77Inverse.ramsey_limit_iff_extremal_clique_rate
