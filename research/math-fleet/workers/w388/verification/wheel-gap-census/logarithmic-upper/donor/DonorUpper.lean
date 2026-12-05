/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Solution
public import JacobsthalLogGain.ExplicitUnrestricted
public import JacobsthalLogGain.GeneralKExact

/-! A new closed numerical corollary of Rahil Banthia's proof on its pinned
Palomar toolchain. The larger exponent in the second result has its two
reference-integral inputs explicitly in the theorem statement. -/

@[expose] public section

namespace W388Upper

open Filter Asymptotics LogGain OAI.Erdos970
open ErdosBoundaryIntegral ErdosBoundaryLoss Erdos970Dependency.InvariantCostBound

private theorem retained {A c : ℝ} (hA : 0 < A)
    (href : A < -(1:ℝ)/100 + 2*signedCoefficientI/costMass)
    (hcoef : c ≤ A*(99999/100000:ℝ)^2*(1-4*(1/10000000:ℝ))) :
    FixedTransfer.BaseAt c := by
  have h := Source.core_at_retention (A := A) (s := 99999/100000) (t := 1/10000000)
    hA href (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold FixedTransfer.BaseAt
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with z hz hl
  intro a
  apply le_trans _ (hz a)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right hcoef (Real.log_pos hl).le

private theorem bounds {κ ε c : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1)
    (he : 0 < ε) (margin : (2001/1000:ℝ)*(κ+ε) < c)
    (hbase : FixedTransfer.BaseAt c) :
    ((fun x : ℕ => (PrimeCovering.Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log x)^(2+2*κ))) ∧
    ((fun k : ℕ => (PrimeCovering.h k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ)^2 / (Real.log k)^(2*κ))) := by
  constructor
  · exact FixedTransfer.fixed_power (P := 2001/1000) hk hk1 he (by norm_num) margin hbase
      ProgressionBridge.sharp_progression_2001
  · exact GeneralK.signed_fixed_of_estimates (P := 2001/1000) hk hk1 he (by norm_num) margin hbase
      ProgressionBridge.sharp_progression_2001

/-- The two published kernel estimates on the omission integral and invariant
mass give a common exponent strictly above 1/8, without an added hypothesis. -/
theorem upper_127 :
    ((fun x : ℕ => (PrimeCovering.Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log x)^(2+(127/1000:ℝ)))) ∧
    ((fun k : ℕ => (PrimeCovering.h k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ)^2 / (Real.log k)^(127/1000:ℝ))) := by
  have hi := EighthReference.integral_gt_eighth
  have hm := CostBound.costMass_lt
  have hq : (1271:ℝ)/10000 < -(1:ℝ)/100 + 2*signedCoefficientI/costMass := by
    have h : (1371:ℝ)/10000 < 2*signedCoefficientI/costMass := by
      apply (lt_div_iff₀ costMass_pos).mpr
      linarith
    linarith
  have base : FixedTransfer.BaseAt ((12709:ℝ)/100000) :=
    retained (A := 1271/10000) (by norm_num) hq (by norm_num)
  rw [show (127/1000:ℝ) = 2 * (127/2000:ℝ) by norm_num]
  exact bounds (κ := 127/2000) (ε := 1/10000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) base

/-- This larger gain uses the independently certified real-number enclosures
as hypotheses and the donor's already formalized progression coefficient 2.001. -/
theorem upper_1473_of_enclosures
    (hi : (3593446:ℝ)/10000000 < signedCoefficientI)
    (hm : costMass < (4564748:ℝ)/1000000) :
    ((fun x : ℕ => (PrimeCovering.Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (x : ℝ)^2 / (Real.log x)^(2+(1473/10000:ℝ)))) ∧
    ((fun k : ℕ => (PrimeCovering.h k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ)^2 / (Real.log k)^(1473/10000:ℝ))) := by
  have hq : (14744:ℝ)/100000 < -(1:ℝ)/100 + 2*signedCoefficientI/costMass := by
    have h : (15744:ℝ)/100000 < 2*signedCoefficientI/costMass := by
      apply (lt_div_iff₀ costMass_pos).mpr
      linarith
    linarith
  have base : FixedTransfer.BaseAt ((14742:ℝ)/100000) :=
    retained (A := 14744/100000) (by norm_num) hq (by norm_num)
  rw [show (1473/10000:ℝ) = 2 * (1473/20000:ℝ) by norm_num]
  exact bounds (κ := 1473/20000) (ε := 1/10000000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) base

#print axioms upper_127
#print axioms upper_1473_of_enclosures

end W388Upper
