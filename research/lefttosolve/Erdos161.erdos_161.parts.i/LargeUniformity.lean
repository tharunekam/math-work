import FourStep
import TTwo

/-! At uniformity at least four the zero-density threshold and every positive-density
threshold have different asymptotic orders. Restrict the vertex count to 2^N.
The former grows at most logarithmically in N, while the latter has a power lower bound.
The positive-density bound comes from the pinned proof of Mubayi's theorem in PartTwo. -/

namespace Erdos161Large
open Filter Asymptotics
open Erdos161Endpoint Erdos161Threshold

private theorem dyadic_atTop : Tendsto (fun N : ℕ => 2^N) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop M] with N hN
  exact hN.trans (Nat.lt_two_pow_self.le)

private noncomputable abbrev F (t : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  Hypergraph.balancedColoringThreshold n t α

private theorem dyadic_zero {t : ℕ} (ht : 4 ≤ t) :
    (fun N : ℕ => F t 0 (2^N)) =O[atTop] (fun N : ℕ => Real.log (N : ℝ)) := by
  obtain ⟨C,_,bound⟩ := Erdos161Graph.upper (α:=0) le_rfl (by norm_num)
  have ltop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let d : ℝ := 1+(t-4 : ℕ)
  apply isBigO_iff.mpr
  refine ⟨2*C+d,?_⟩
  filter_upwards [bound,ltop.eventually_ge_atTop 1] with N hg hlog
  have graph : F 2 0 N ≤ C * Real.log N := by
    norm_num [scale] at hg
    exact hg
  have four := four_le_twice_graph_add_one (n:=2^N) (N:=N) le_rfl
  have many := threshold_zero_le_four_add (2^N) t ht
  have boundNat : Hypergraph.balancedColoringThreshold (2^N) t 0 ≤
      2*Hypergraph.balancedColoringThreshold N 2 0 + 1 + (t-4) := by omega
  have boundReal : F t 0 (2^N) ≤ 2*F 2 0 N + d := by
    dsimp [F,d]
    exact_mod_cast (show Hypergraph.balancedColoringThreshold (2^N) t 0 ≤
      2*Hypergraph.balancedColoringThreshold N 2 0 + (1+(t-4)) by omega)
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  have dd : d ≤ d*Real.log N := by nlinarith only [mul_nonneg d0 (sub_nonneg.mpr hlog)]
  change ‖(Hypergraph.balancedColoringThreshold (2^N) t 0 : ℝ)‖ ≤ (2*C+d)*‖Real.log N‖
  rw [Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log N)]
  change F t 0 (2^N) ≤ (2*C+d)*Real.log N
  nlinarith only [boundReal,graph,dd]

private theorem dyadic_positive {t : ℕ} (ht : 3 ≤ t) {α : ℝ} (ha : 0 < α) :
    (fun N : ℕ => (N : ℝ)^(((t:ℝ)-1)⁻¹)) =O[atTop] (fun N : ℕ => F t α (2^N)) := by
  classical
  let r : ℝ := ((t:ℝ)-1)⁻¹
  obtain ⟨c,hc,obs⟩ := Erdos161Dominant.lower t ht α ha
  have lower : ∀ᶠ n : ℕ in atTop, c*(Real.log n)^r ≤ F t α n := by
    filter_upwards [obs] with n hn
    apply lower_of_obstruction
    intro col
    obtain ⟨X,large,b,small⟩ := hn col
    exact ⟨X,large,fun bal => (not_lt_of_ge (bal b).2) small⟩
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply isBigO_iff''.mpr
  refine ⟨c*(Real.log 2)^r,mul_pos hc (Real.rpow_pos_of_pos l2 _),?_⟩
  filter_upwards [dyadic_atTop.eventually lower] with N hn
  change c*(Real.log ((2^N : ℕ) : ℝ))^r ≤ F t α (2^N) at hn
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.mul_rpow (Nat.cast_nonneg _) l2.le] at hn
  change c*(Real.log 2)^r*‖(N:ℝ)^r‖ ≤ ‖(Hypergraph.balancedColoringThreshold (2^N) t α : ℝ)‖
  rw [Real.norm_natCast,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) r)]
  change c*(Real.log 2)^r*(N : ℝ)^r ≤ F t α (2^N)
  calc
    _ = c*((N : ℝ)^r*(Real.log 2)^r) := by ring
    _ ≤ _ := hn

/-- A positive density threshold cannot be bounded by a constant multiple
of the zero-density threshold in uniformity at least four. -/
theorem not_positive_bigO_zero {t : ℕ} (ht : 4 ≤ t) {α : ℝ} (ha : 0 < α) :
    ¬ (fun n : ℕ => (Hypergraph.balancedColoringThreshold n t α : ℝ)) =O[atTop]
        (fun n : ℕ => (Hypergraph.balancedColoringThreshold n t 0 : ℝ)) := by
  intro big
  let r : ℝ := ((t:ℝ)-1)⁻¹
  have htr : (4:ℝ) ≤ t := by exact_mod_cast ht
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have transferred : (fun N : ℕ => F t α (2^N)) =O[atTop] (fun N : ℕ => F t 0 (2^N)) :=
    big.comp_tendsto dyadic_atTop
  have upper : (fun N : ℕ => (N:ℝ)^r) =O[atTop] (fun N : ℕ => Real.log (N:ℝ)) :=
    ((dyadic_positive (t:=t) (by omega) ha).trans transferred).trans (dyadic_zero ht)
  have small : (fun N : ℕ => Real.log (N:ℝ)) =o[atTop] (fun N : ℕ => (N:ℝ)^r) :=
    (isLittleO_log_rpow_atTop hr).comp_tendsto tendsto_natCast_atTop_atTop
  have nonzero : ∀ᶠ N : ℕ in atTop, (N:ℝ)^r ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with N hn
    have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact (Real.rpow_pos_of_pos hn' r).ne'
  exact upper.not_isLittleO nonzero.frequently small

theorem zero_not_theta_positive {t : ℕ} (ht : 4 ≤ t) {α : ℝ} (ha : 0 < α) :
    ¬ (fun n : ℕ => (Hypergraph.balancedColoringThreshold n t 0 : ℝ)) =Θ[atTop]
        (fun n : ℕ => (Hypergraph.balancedColoringThreshold n t α : ℝ)) :=
  fun same => not_positive_bigO_zero ht ha same.2

end Erdos161Large

#print axioms Erdos161Large.zero_not_theta_positive
