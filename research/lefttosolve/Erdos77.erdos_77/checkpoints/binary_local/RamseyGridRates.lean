import RamseyGridBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

namespace Erdos77Grid

open Finset Filter
open scoped Topology

noncomputable def missedFraction (N M t : ℕ) : ℝ := by
  classical
  exact (((freshEdges N M).powerset.filter (fun A=>hits N M t A=0)).card : ℝ)/
    (2:ℝ)^(freshEdges N M).card

theorem missedFraction_nonneg (N M t : ℕ) : 0≤missedFraction N M t := by
  unfold missedFraction
  positivity

theorem missedFraction_le {N M t : ℕ} (enough : 2≤t) (rN : t≤N) (rM : t≤M)
    (bigN : 2*t.choose 2≤N) (bigM : 2*t.choose 2≤M) (small : 2*errorBase t≤N*M) :
    missedFraction N M t≤8*((errorBase t:ℝ)/((N:ℝ)*M))^2 := by
  classical
  have bound:=missed_grid_bound N M t enough rN rM bigN bigM small
  have cast : (((freshEdges N M).powerset.filter (fun A=>hits N M t A=0)).card:ℝ)*
      ((N:ℝ)*M)^2≤8*(2:ℝ)^(freshEdges N M).card*(errorBase t:ℝ)^2 :=by exact_mod_cast bound
  have posN : 0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have posM : 0<(M:ℝ):=by exact_mod_cast (show 0<M by omega)
  unfold missedFraction
  rw [div_pow,←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [cast]

theorem even_error (k : ℕ) :
    (errorBase (2*k):ℝ)=8*(k:ℝ)*(2:ℝ)^k := by
  unfold errorBase
  rw [show (2*k+1)/2=k by omega]
  push_cast
  ring

/-- Uniform random completion of all unconstrained pairs in a square grid
of side at least a^k misses a red 2k-transversal with probability tending
to zero whenever a exceeds sqrt(2). This permits arbitrary fixed colors of
all row and column pairs and any sequence of indices tending to infinity. -/
theorem high_rate_square_completion {a : ℝ} (positive : 0<a) (rate : 2<a^2)
    (idx side : ℕ→ℕ) (escapes : Tendsto idx atTop atTop)
    (large : ∀ᶠ n in atTop,a^(idx n)≤(side n:ℝ)) :
    Tendsto (fun n=>missedFraction (side n) (side n) (2*idx n)) atTop (𝓝 0) := by
  let b:=a^2/2
  have ha : 1<a := by nlinarith
  have hb : 1<b := by dsimp only [b];linarith
  have pa := (tendsto_pow_const_div_const_pow_of_one_lt 2 ha).comp escapes
  have pb := (tendsto_pow_const_div_const_pow_of_one_lt 2 hb).comp escapes
  have smallA : ∀ᶠ n in atTop,((idx n:ℕ):ℝ)^2/a^(idx n)<1/8 :=
    pa.eventually (eventually_lt_nhds (by norm_num))
  have smallB : ∀ᶠ n in atTop,((idx n:ℕ):ℝ)^2/b^(idx n)<1/16 :=
    pb.eventually (eventually_lt_nhds (by norm_num))
  have top : Tendsto (fun n=>8*(8*(((idx n:ℕ):ℝ)^2/b^(idx n)))^2) atTop (𝓝 0) :=by
    simpa only [mul_zero,zero_pow (by decide : 2≠0)] using
      (tendsto_const_nhds (x:=(8:ℝ))).mul (((tendsto_const_nhds (x:=(8:ℝ))).mul pb).pow 2)
  apply squeeze_zero' (Eventually.of_forall fun n=>missedFraction_nonneg _ _ _) _ top
  filter_upwards [large,smallA,smallB,escapes.eventually (eventually_ge_atTop 1)] with n hs hA hB hi
  let k:=idx n
  let N:=side n
  have ap : 0<a^k := pow_pos positive k
  have bp : 0<b^k := pow_pos (by linarith) k
  have npos : 0<(N:ℝ) := lt_of_lt_of_le ap hs
  have aCap : 8*(k:ℝ)^2≤(N:ℝ) := by
    have h:= (div_lt_iff₀ ap).mp hA
    linarith
  have natCap : 8*k^2≤N:=by exact_mod_cast aCap
  have bCap : 16*(k:ℝ)^2≤b^k := by
    have h:= (div_lt_iff₀ bp).mp hB
    linarith
  have combined : b^k*(2:ℝ)^k=(a^k)^2 :=by
    rw [←mul_pow,show b*2=a^2 by dsimp only [b];ring]
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have side2 : (a^k)^2≤(N:ℝ)^2 := pow_le_pow_left₀ ap.le hs 2
  have kreal : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show 1≤k from hi)
  have linear : (k:ℝ)≤(k:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr kreal) (by positivity : 0≤(k:ℝ))]
  have linPow:=mul_le_mul_of_nonneg_right linear (by positivity : 0≤(2:ℝ)^k)
  have scale : 2*(errorBase (2*k):ℝ)≤(N:ℝ)*(N:ℝ) :=by
    rw [even_error]
    have h:=mul_le_mul_of_nonneg_right bCap (by positivity : 0≤(2:ℝ)^k)
    rw [combined] at h
    nlinarith only [h,side2,linPow]
  have sc : 2*errorBase (2*k)≤N*N :=by exact_mod_cast scale
  have kpos : 1≤k:=hi
  have range : 2*k≤N :=by nlinarith only [natCap,kpos,Nat.mul_le_mul_left k kpos]
  have size : 2*(2*k).choose 2≤N :=by
    have h:=Nat.mul_le_mul_left 2 (Nat.choose_le_pow (2*k) 2)
    nlinarith only [h,natCap]
  have frac := missedFraction_le (by omega : 2≤2*k) range range size size sc
  have ratio : (errorBase (2*k):ℝ)/((N:ℝ)*(N:ℝ)) ≤ 8*((k:ℝ)^2/b^k) :=by
    rw [even_error,←mul_div_assoc 8 ((k:ℝ)^2) (b^k)]
    apply (div_le_div_iff₀ (by positivity) bp).2
    calc
      (8*(k:ℝ)*(2:ℝ)^k)*b^k=(8*(k:ℝ))*(b^k*(2:ℝ)^k) := by ring
      _ = (8*(k:ℝ))*(a^k)^2 := by rw [combined]
      _ ≤ (8*(k:ℝ)^2)*((N:ℝ)*(N:ℝ)) := by
        simpa only [pow_two] using mul_le_mul (mul_le_mul_of_nonneg_left linear (by norm_num : (0:ℝ)≤8)) side2 (sq_nonneg _) (by positivity)
  exact frac.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio 2) (by norm_num))

end Erdos77Grid

#print axioms Erdos77Grid.even_error
#print axioms Erdos77Grid.missedFraction_nonneg
#print axioms Erdos77Grid.missedFraction_le
#print axioms Erdos77Grid.high_rate_square_completion
