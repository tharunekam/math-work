module

prelude
public import BilateralConverseBounds
public import CubicCountInterpolation

@[expose] public section
namespace Erdos41.BilateralCountingEquivalence
open Set Filter CubicLimitBins CubicDilationObstruction CubicSlowVariation CubicCountInterpolation
open TwoDilationCounting DirectedDensityCriterion BilateralCountingCriterion
open scoped Topology

noncomputable def normalized (A : Set ℕ) (N : ℕ) :=
  (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)

private theorem bounded (A : Set ℕ) (B3 : NtupleCondition A 3) :
    ∀ᶠ N : ℕ in atTop,normalized A N≤12 := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N large
  have upper := compare A N (by omega)
  have cap := density_bound A B3 (ceiling N)
  exact upper.trans (by linarith)

private theorem low_cutoff (A : Set ℕ) (δ ε : ℝ) (dp : 0<δ) (ep : 0<ε) (m N : ℕ)
    (late : (3*m+6)^3<N) (small : normalized A N<ε*δ/12) :
    ∃u : ℕ,m≤u ∧ fraction (bilateral A δ) u<ε := by
  let c := ceiling N
  let u := (c-1)/3
  have hit : N≤c^3 := ceiling_spec N
  have grow : 3*m+6<c := by
    by_contra! h
    have bad := Nat.pow_le_pow_left h 3
    omega
  have cp : 0<c := by omega
  have up : 0<u := by unfold u; omega
  have mu : m≤u := by unfold u; omega
  have csmall : c≤6*u := by unfold u; omega
  have prev : (c-1)^3<N := ceiling_previous N cp
  have left : (3*u)^3≤N := le_trans (Nat.pow_le_pow_left (show 3*u≤c-1 by unfold u; omega) 3) prev.le
  have countle : count A (3*u)≤(A∩Icc 1 N).ncard := by
    rw [←card_prefix]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨a,b,d⟩ := member_prefix.mp hx
    exact member_prefix.mpr ⟨a,b,d.trans left⟩
  have r : (N:ℝ)^(1/3:ℝ)≤(c:ℝ) := by
    have le : (N:ℝ)≤(c:ℝ)^3 := by exact_mod_cast hit
    have e := Real.rpow_le_rpow (Nat.cast_nonneg N) le (by norm_num : (0:ℝ)≤1/3)
    rwa [cubert] at e
  have nr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have rootp := Real.rpow_pos_of_pos nr (1/3:ℝ)
  change ((A∩Icc 1 N).ncard:ℝ)/(N:ℝ)^(1/3:ℝ)<ε*δ/12 at small
  have raw := (div_lt_iff₀ rootp).mp small
  have le : (c:ℝ)≤6*(u:ℝ) := by exact_mod_cast csmall
  have R := mul_le_mul_of_nonneg_left (r.trans le) (show 0≤ε*δ/12 by positivity)
  have B := BilateralConverseBounds.bound A δ dp u
  have C : (count A (3*u):ℝ)≤((A∩Icc 1 N).ncard:ℝ) := by exact_mod_cast countle
  have ur : 0<(u:ℝ) := by exact_mod_cast up
  refine ⟨u,mu,(div_lt_iff₀ ur).mpr ?_⟩
  apply (mul_lt_mul_left dp).mp
  nlinarith only [B,C,raw,R,mul_pos (mul_pos ep dp) ur]

/-- The exact upstream liminf vanishes exactly when every bilateral
exception frequency has arbitrarily small proportions at arbitrarily late
cutoffs. The prime and sign may both change between cutoffs. -/
theorem liminf_iff_lower_bilateral (A : Set ℕ) (B3 : NtupleCondition A 3) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 ↔
      ∀δ : ℝ,0<δ → LowerZeroCount (bilateral A δ) := by
  constructor
  · intro zero δ dp ε ep m
    have cob := Filter.IsCoboundedUnder.of_frequently_le (bounded A B3).frequently
    have target : Filter.atTop.liminf (normalized A)<ε*δ/12 := by
      change Filter.atTop.liminf (normalized A)=0 at zero
      rw [zero]
      positivity
    have freq := Filter.frequently_lt_of_liminf_lt cob target
    obtain ⟨N,late,small⟩ := Filter.frequently_atTop.mp freq ((3*m+6)^3+1)
    exact low_cutoff A δ ε dp ep m N (by omega) small
  · exact BilateralCountingCriterion.liminf_zero A B3

/-- The forward implication here holds for every set, using only the
point-count bound at 3v. -/
theorem full_converse (A : Set ℕ) (zero : Tendsto (normalized A) atTop (𝓝 0)) (δ : ℝ) (dp : 0<δ) :
    Tendsto (fraction (bilateral A δ)) atTop (𝓝 0) := by
  have cofinal : Tendsto (fun v : ℕ => (3*v)^3) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with v large
    exact (show m≤3*v by omega).trans (Nat.le_self_pow (by decide) _)
  have upper : Tendsto (fun v : ℕ => (3/δ)*normalized A ((3*v)^3)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3/δ:ℝ)) atTop (𝓝 (3/δ))).mul (zero.comp cofinal)
  apply tendsto_order.2
  constructor
  · intro a neg
    exact Filter.Eventually.of_forall fun v => neg.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro ε ep
    filter_upwards [upper.eventually (Iio_mem_nhds ep),eventually_ge_atTop (1:ℕ)] with v small positive
    have vr : 0<(v:ℝ) := by exact_mod_cast (show 0<v by omega)
    have id : (3/δ)*normalized A ((3*v)^3)=(count A (3*v):ℝ)/(δ*(v:ℝ)) := by
      unfold normalized
      rw [Nat.cast_pow,cubert,←card_prefix]
      change (3/δ)*((count A (3*v):ℝ)/((3*v:ℕ):ℝ))=_
      push_cast
      field_simp [dp.ne',vr.ne'] <;> ring
    apply lt_of_le_of_lt _ small
    rw [id]
    apply (div_le_div_iff₀ vr (mul_pos dp vr)).mpr
    have h := mul_le_mul_of_nonneg_right (BilateralConverseBounds.bound A δ dp v) vr.le
    linarith

theorem tendsto_iff_bilateral (A : Set ℕ) (B3 : NtupleCondition A 3) :
    Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) ↔
      ∀δ : ℝ,0<δ → Tendsto (fraction (bilateral A δ)) atTop (𝓝 0) := by
  exact ⟨full_converse A,BilateralCountingCriterion.full_zero A B3⟩

end Erdos41.BilateralCountingEquivalence
#print axioms Erdos41.BilateralCountingEquivalence.liminf_iff_lower_bilateral
#print axioms Erdos41.BilateralCountingEquivalence.full_converse
#print axioms Erdos41.BilateralCountingEquivalence.tendsto_iff_bilateral
