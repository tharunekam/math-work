module

prelude
public import TwoDilationFrequency

@[expose] public section
namespace Erdos41.TwoDilationStatistical
open Set Filter CubicLimitBins CubicDilationObstruction CubicSlowVariation TwoDilationFrequency
open scoped Topology

theorem count_mono (A : Set ℕ) {u v : ℕ} (le : u≤v) : count A u≤count A v := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a,b,c⟩ := member_prefix.mp hx
  exact member_prefix.mpr ⟨a,b,c.trans (Nat.pow_le_pow_left le 3)⟩

/-- One dense cube radius forces a positive fraction of large factor-two
or factor-three drifts in one comparably sized interval. -/
theorem one_base_frequency (P : ℕ) (pp : 0<P) :
    ∃K t : ℕ,0<K ∧ 0<t ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,0<v →
      v≤P*count A v → v+1≤K*(activeBases A t v ((2*K)*v)).card := by
  obtain ⟨K,t,kp,tp,all⟩ := interval_frequency (2*P) (Nat.mul_pos (by decide) pp)
  refine ⟨K,t,kp,tp,?_⟩
  intro A B3 v vp dense
  have block (w : ℕ) (lo : v≤w) (hi : w≤2*v) : w≤(2*P)*count A w := by
    have increase := Nat.mul_le_mul_left P (count_mono A lo)
    have h := Nat.mul_le_mul_left 2 (dense.trans increase)
    simpa only [←Nat.mul_assoc] using hi.trans h
  have batch := all A B3 v (2*v) vp block
  rwa [show 2*v+1-v=v+1 by omega,show K*(2*v)=(2*K)*v by ring] at batch

/-- For each fixed positive tolerance, the exceptional bases for the two
drifts together have zero ordinary asymptotic density. -/
def SparseDrift (A : Set ℕ) := ∀t : ℕ,0<t →
  Tendsto (fun N : ℕ => ((activeBases A t 1 N).card:ℝ)/(N:ℝ)) atTop (𝓝 0)

private theorem no_dense_eventually (A : Set ℕ) (B3 : NtupleCondition A 3) (thin : SparseDrift A)
    (P : ℕ) (pp : 0<P) : ∀ᶠ v : ℕ in atTop,P*count A v<v := by
  classical
  obtain ⟨K,t,kp,tp,all⟩ := one_base_frequency P pp
  let c := 2*K
  have cp : 0<c := Nat.mul_pos (by decide) kp
  have cof : Tendsto (fun v : ℕ => c*v) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with v hv
    exact hv.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right v (show 1≤c by omega))
  have kr : 0<(K:ℝ) := by exact_mod_cast kp
  have cr : 0<(c:ℝ) := by exact_mod_cast cp
  have threshold : 0<(1:ℝ)/((K:ℝ)*c) := by positivity
  have small := ((thin t tp).comp cof).eventually (Iio_mem_nhds threshold)
  filter_upwards [small,eventually_ge_atTop (1:ℕ)] with v low vp
  by_contra! dense
  have lower := all A B3 v (by omega) dense
  have sub : activeBases A t v (c*v) ⊆ activeBases A t 1 (c*v) := by
    intro x hx
    obtain ⟨bound,active⟩ := Finset.mem_filter.mp hx
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp bound
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,r⟩,active⟩
  let q := (activeBases A t 1 (c*v)).card
  have cap := Nat.mul_le_mul_left K (Finset.card_le_card sub)
  have num : v+1≤K*q := lower.trans cap
  change (q:ℝ)/((c*v:ℕ):ℝ)<1/((K:ℝ)*c) at low
  have vr : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
  rw [Nat.cast_mul] at low
  have strict := (div_lt_div_iff₀ (mul_pos cr vr) (mul_pos kr cr)).mp low
  have tr : (v:ℝ)+1≤(K:ℝ)*(q:ℝ) := by exact_mod_cast num
  have bad := mul_le_mul_of_nonneg_left tr cr.le
  nlinarith

theorem cube_zero_of_integer (A : Set ℕ)
    (sparse : ∀P : ℕ,0<P → ∀ᶠ v : ℕ in atTop,P*count A v<v) :
    Tendsto (density A) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a neg
    exact Filter.Eventually.of_forall fun v => lt_of_lt_of_le neg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro b bp
    obtain ⟨P,huge⟩ := exists_nat_gt (1/b)
    have grow : 1<(P:ℝ)*b := (div_lt_iff₀ bp).mp huge
    have pp : 0<P := by
      by_contra! z
      have e : P=0 := by omega
      simp [e] at grow
    filter_upwards [sparse P pp,eventually_ge_atTop (1:ℕ)] with v low vp
    have pr : (0:ℝ)<P := by exact_mod_cast pp
    have vr : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
    have sparse : (P:ℝ)*(count A v:ℝ)<v := by exact_mod_cast low
    have room := mul_lt_mul_of_pos_right grow vr
    apply (div_lt_iff₀ vr).mpr
    apply (mul_lt_mul_left pr).mp
    nlinarith

theorem cube_zero (A : Set ℕ) (B3 : NtupleCondition A 3) (thin : SparseDrift A) :
    Tendsto (density A) atTop (𝓝 0) :=
  cube_zero_of_integer A (no_dense_eventually A B3 thin)

/-- Statistical convergence of the two explicit drifts already forces
ordinary convergence of the full normalized counting function. -/
theorem full_zero (A : Set ℕ) (h_triple : NtupleCondition A 3) (thin : SparseDrift A) :
    Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  CubicCountInterpolation.full_zero_of_cube A (cube_zero A h_triple thin)

theorem liminf_zero (A : Set ℕ) (h_triple : NtupleCondition A 3) (thin : SparseDrift A) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 :=
  (full_zero A h_triple thin).liminf_eq

end Erdos41.TwoDilationStatistical
#print axioms Erdos41.TwoDilationStatistical.one_base_frequency
#print axioms Erdos41.TwoDilationStatistical.cube_zero
#print axioms Erdos41.TwoDilationStatistical.full_zero
#print axioms Erdos41.TwoDilationStatistical.liminf_zero
