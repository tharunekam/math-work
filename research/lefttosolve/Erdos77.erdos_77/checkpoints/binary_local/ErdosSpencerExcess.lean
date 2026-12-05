import ErdosSpencerCutoffGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Erdos77SpencerExact

open Filter
open scoped Topology

noncomputable def cutoffRoot (k : ℕ) : ℝ :=(cutoff k:ℝ)^(1/(k:ℝ))
noncomputable def excessRoot (k : ℕ) : ℝ :=
  ((SimpleGraph.diagonalRamsey k:ℝ)/(cutoff k:ℝ))^(1/(k:ℝ))

theorem cutoff_root_limit : Tendsto cutoffRoot atTop (𝓝 (Real.sqrt 2)) :=by
  let q:=Real.sqrt 2
  let Z:=fun k : ℕ=>(cutoff k:ℝ)/((k:ℝ)*q^k)
  have qp : 0<q:=by dsimp only [q];positivity
  have hZ : Tendsto Z atTop (𝓝 (q/Real.exp 1)):=cutoff_prefactor
  have w : Tendsto (fun k : ℕ=>1/(k:ℝ)) atTop (𝓝 0):=tendsto_one_div_atTop_nhds_zero_nat
  have one : Tendsto (fun k : ℕ=>(Z k)^(1/(k:ℝ))) atTop (𝓝 1):=by
    simpa only [Real.rpow_zero] using hZ.rpow w (Or.inl (by positivity))
  have kn : Tendsto (fun k : ℕ=>(k:ℝ)^(1/(k:ℝ))) atTop (𝓝 1):=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have prod : Tendsto (fun k : ℕ=>(Z k)^(1/(k:ℝ))*(k:ℝ)^(1/(k:ℝ))*q) atTop (𝓝 q):=by
    simpa only [one_mul] using (one.mul kn).mul_const q
  apply prod.congr'
  filter_upwards [eventually_ge_atTop 1] with k large
  have kp : (0:ℝ)<k:=by exact_mod_cast large
  have zp : 0≤Z k:=by dsimp only [Z];positivity
  have back : (Z k*(k:ℝ))*q^k=(cutoff k:ℝ) :=by
    dsimp only [Z]
    field_simp [kp.ne',qp.ne']
  have root : (q^k)^(1/(k:ℝ))=q :=by
    rw [←Real.rpow_natCast,←Real.rpow_mul qp.le]
    rw [show (k:ℝ)*(1/(k:ℝ))=1 by field_simp]
    exact Real.rpow_one q
  change (Z k)^(1/(k:ℝ))*(k:ℝ)^(1/(k:ℝ))*q=(cutoff k:ℝ)^(1/(k:ℝ))
  calc
    _ = ((Z k*(k:ℝ))*q^k)^(1/(k:ℝ)) :=by
      rw [Real.mul_rpow (mul_nonneg zp kp.le) (pow_nonneg qp.le _),Real.mul_rpow zp kp.le,root]
    _ = _ :=by rw [back]

theorem lower_endpoint (a : ℝ) (lt : a<Real.sqrt 2) :
    ∀ᶠ k : ℕ in atTop,a<Erdos77Bounds.normalizedRamseyRoot k :=by
  filter_upwards [cutoff_root_limit.eventually (eventually_lt_nhds lt),eventually_ge_atTop 3]
    with k near large
  exact near.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast (cutoff_lt_diagonalRamsey large).le) (by positivity))

theorem excess_eq (k : ℕ) : excessRoot k=Erdos77Bounds.normalizedRamseyRoot k/cutoffRoot k :=
  Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) _

/-- The missing exponential rate is exactly that of the multiplicative
gap between true extremal order and the optimized local-lemma construction. -/
theorem ramsey_limit_iff_excess (L : ℝ) :
    Tendsto Erdos77Bounds.normalizedRamseyRoot atTop (𝓝 L) ↔
    Tendsto excessRoot atTop (𝓝 (L/Real.sqrt 2)) :=by
  constructor
  · intro h
    exact (h.div cutoff_root_limit (by positivity)).congr'
      (Eventually.of_forall fun k=>(excess_eq k).symm)
  · intro h
    have qp : 0<Real.sqrt 2:=by positivity
    have prod:=h.mul cutoff_root_limit
    rw [div_mul_cancel₀ L qp.ne'] at prod
    apply prod.congr'
    filter_upwards [eventually_ge_atTop 3] with k hk
    have mc : k≤cutoff k:=(cutoff_feasible hk).1
    have mp : (0:ℝ)<cutoff k:=by exact_mod_cast (show 0<cutoff k by omega)
    have p : 0<cutoffRoot k:=Real.rpow_pos_of_pos mp _
    change excessRoot k*cutoffRoot k=_
    rw [excess_eq,div_mul_cancel₀ _ p.ne']

end Erdos77SpencerExact

#print axioms Erdos77SpencerExact.cutoff_root_limit
#print axioms Erdos77SpencerExact.lower_endpoint
#print axioms Erdos77SpencerExact.excess_eq
#print axioms Erdos77SpencerExact.ramsey_limit_iff_excess
