import FormalConjectures.ErdosProblems.«66»
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! An analytic bridge from the finite search's integer envelope to the
natural-logarithm limit in Erdős Problem 66. -/

open AdditiveCombinatorics Filter
open scoped Topology

namespace Erdos66Certificates

/-- The integer envelope checked by the finite dyadic search. -/
def dyadicRow (n r : ℕ) : Prop :=
  let k := Nat.log 2 (n + 1)
  let radius := 2 * (Nat.sqrt (k - 1) + 1)
  2 * k ≤ r + radius ∧ r ≤ 2 * k + radius

private theorem level_bounds (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 (n+1) : ℝ) ≤ Real.logb 2 n + 1 ∧
      Real.logb 2 n ≤ (Nat.log 2 (n+1) : ℝ) + 1 := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hx : Real.logb 2 ((n+1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) := by
    apply Real.logb_le_logb_of_le htwo (by positivity)
    push_cast
    linarith
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne',
    Real.logb_self_eq_one htwo] at hx
  have hfloor := Nat.lt_floor_add_one (Real.logb (2 : ℕ) ((n+1 : ℕ) : ℝ))
  rw [Real.natFloor_logb_natCast] at hfloor
  have hL : (Nat.log 2 (n+1) : ℝ) ≤ Real.logb 2 ((n+1 : ℕ) : ℝ) := by
    simpa using Real.natLog_le_logb (n+1) 2
  have hmono : Real.logb 2 n ≤ Real.logb 2 ((n+1 : ℕ) : ℝ) := by
    apply Real.logb_le_logb_of_le htwo hp
    push_cast
    linarith
  constructor
  · linarith
  · exact hmono.trans hfloor.le

/-- The envelope forces the natural-log constant, even when finitely many
initial rows are unconstrained. -/
theorem tendsto_of_dyadic_rows (r : ℕ → ℕ)
    (hr : ∀ n ≥ 64, dyadicRow n (r n)) :
    Tendsto (fun n : ℕ => (r n : ℝ) / Real.log n) atTop (𝓝 (2 / Real.log 2)) := by
  have htop : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun n : ℕ => (r n : ℝ) / Real.logb 2 n) atTop (𝓝 2) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let B := 4 / ε
    have hB : 0 < B := by dsimp [B]; positivity
    have hBε : B * ε = 4 := by dsimp [B]; field_simp [ne_of_gt hε]
    filter_upwards [eventually_ge_atTop (64 : ℕ),
      htop.eventually (eventually_ge_atTop (B^2 + 4*B + 2))] with n hn hx
    let x := Real.logb 2 (n : ℝ)
    let k := Nat.log 2 (n+1)
    let s := Nat.sqrt (k-1)
    change B^2 + 4*B + 2 ≤ x at hx
    have hxpos : 0 < x := by nlinarith [sq_nonneg B]
    obtain ⟨hku, hkl⟩ := level_bounds n (by omega)
    change (k : ℝ) ≤ x + 1 at hku
    change x ≤ (k : ℝ) + 1 at hkl
    have hsN : s^2 ≤ k := (Nat.sqrt_le' (k-1)).trans (Nat.sub_le _ _)
    have hs : (s : ℝ)^2 ≤ k := by exact_mod_cast hsN
    obtain ⟨hlo, hhi⟩ := hr n hn
    change 2*k ≤ r n + 2*(s+1) at hlo
    change r n ≤ 2*k + 2*(s+1) at hhi
    have hl : 2*(k : ℝ) ≤ (r n : ℝ) + 2*((s : ℝ)+1) := by exact_mod_cast hlo
    have hu : (r n : ℝ) ≤ 2*(k : ℝ) + 2*((s : ℝ)+1) := by exact_mod_cast hhi
    have herr : |(r n : ℝ) - 2*x| ≤ 2*(s : ℝ)+4 := by
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbnd : B*(2*(s : ℝ)+4) ≤ 2*x := by
      nlinarith [sq_nonneg ((s : ℝ) - B)]
    have hstrict : 2*x < B*(ε*x) := by rw [← mul_assoc, hBε]; linarith
    have hprod := (mul_le_mul_of_nonneg_left herr hB.le).trans_lt (hbnd.trans_lt hstrict)
    have hnum : |(r n : ℝ) - 2*x| < ε*x := by
      by_contra! hbad
      exact (not_le_of_gt hprod) (mul_le_mul_of_nonneg_left hbad hB.le)
    change dist ((r n : ℝ)/x) 2 < ε
    have hid : (r n : ℝ)/x - 2 = ((r n : ℝ) - 2*x)/x := by
      field_simp [ne_of_gt hxpos]
    rw [Real.dist_eq, hid, abs_div, abs_of_pos hxpos, div_lt_iff₀ hxpos]
    exact hnum
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  simpa only [Real.logb, div_div, div_mul_cancel₀ _ hlog] using
    hbase.div_const (Real.log 2)

theorem erdos66_of_dyadic_rows (A : Set ℕ)
    (hA : ∀ n ≥ 64, dyadicRow n (sumRep A n)) : type_of% @Erdos66.erdos_66 := by
  refine ⟨A, 2 / Real.log 2, div_ne_zero (by norm_num) ?_, tendsto_of_dyadic_rows _ hA⟩
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

end Erdos66Certificates

#print axioms Erdos66Certificates.tendsto_of_dyadic_rows
#print axioms Erdos66Certificates.erdos66_of_dyadic_rows
