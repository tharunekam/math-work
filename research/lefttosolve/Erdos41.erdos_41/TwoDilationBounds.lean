module

prelude
public import CubicCountInterpolation
public import CubicCountUpper
public import SmoothDilationRatios

@[expose] public section
namespace Erdos41.TwoDilationCounting
open Set Filter CubicLimitBins CubicDilationObstruction CubicSlowVariation SmoothDilationRatios
open scoped Topology

private theorem mul_cofinal (a : ℕ) (p : 0<a) :
    Tendsto (fun v : ℕ => a*v) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n large
  exact large.trans (by simpa using Nat.mul_le_mul_right n (show 1≤a by omega))

theorem stable_mul {A : Set ℕ} {a b : ℕ} (bp : 0<b) (ha : StableAt A a) (hb : StableAt A b) :
    StableAt A (a*b) := by
  change Tendsto (fun v : ℕ => density A (a*v)-density A v) atTop (𝓝 0) at ha
  change Tendsto (fun v : ℕ => density A (b*v)-density A v) atTop (𝓝 0) at hb
  have t : Tendsto (fun v : ℕ =>
      (density A (a*(b*v))-density A (b*v))+(density A (b*v)-density A v)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,add_zero] using (ha.comp (mul_cofinal b bp)).add hb
  apply t.congr'
  exact Filter.Eventually.of_forall fun v => by
    change (density A (a*(b*v))-density A (b*v))+(density A (b*v)-density A v)=
      density A ((a*b)*v)-density A v
    rw [Nat.mul_assoc]
    ring

private theorem stable_pow {A : Set ℕ} {a : ℕ} (ap : 0<a) (h : StableAt A a) (k : ℕ) :
    StableAt A (a^k) := by
  induction k with
  | zero => simpa [StableAt] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  | succ k ih =>
    rw [pow_succ]
    exact stable_mul ap ih h

theorem stable_smooth {A : Set ℕ} (two : StableAt A 2) (three : StableAt A 3)
    (s : ℕ) (hs : Smooth s) : StableAt A s := by
  obtain ⟨i,j,rfl⟩ := hs
  exact stable_mul (Nat.pow_pos (by decide)) (stable_pow (by decide) two i) (stable_pow (by decide) three j)

private theorem density_pos (A : Set ℕ) (v : ℕ) : 0≤density A v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem density_bound (A : Set ℕ) (B3 : NtupleCondition A 3) (v : ℕ) :
    density A v≤6 := by
  by_cases z : v=0
  · simp [density,z]
  have pos : 0<v := by omega
  apply (div_le_iff₀ (show 0<(v:ℝ) by exact_mod_cast pos)).2
  exact_mod_cast (CubicCountUpper.six_bound A B3 v pos).le

private theorem order_scaled (A : Set ℕ) (a b v : ℕ) (ap : 0<a) (bp : 0<b) (vp : 0<v)
    (h : a≤b) : (a:ℝ)*density A (a*v)≤(b:ℝ)*density A (b*v) := by
  have ev := Nat.pow_le_pow_left (Nat.mul_le_mul_right v h) 3
  have counts : count A (a*v)≤count A (b*v) := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨mem,low,high⟩ := member_prefix.mp hx
    exact member_prefix.mpr ⟨mem,low,high.trans ev⟩
  have id (m : ℕ) (mp : 0<m) : (m:ℝ)*density A (m*v)=(count A (m*v):ℝ)/(v:ℝ) := by
    have m0 : (m:ℝ)≠0 := by exact_mod_cast mp.ne'
    have v0 : (v:ℝ)≠0 := by exact_mod_cast vp.ne'
    unfold density
    push_cast
    field_simp [m0,v0] <;> ring
  rw [id a ap,id b bp]
  exact div_le_div_of_nonneg_right (by exact_mod_cast counts) (Nat.cast_nonneg _)

private theorem lower_smooth_bound (A : Set ℕ) (B3 : NtupleCondition A 3) (d a b v : ℕ)
    (dp : 0<d) (ap : 0<a) (bp : 0<b) (vp : 0<v) (η : ℝ) (ep : 0≤η)
    (near : (1-η)*((b:ℝ)*d)≤a) (order : a≤b*d) :
    density A (a*v)-6*η≤density A (b*(d*v)) := by
  have bd : (0:ℝ)<(b:ℝ)*d := by exact_mod_cast Nat.mul_pos bp dp
  have ord := order_scaled A a (b*d) v ap (Nat.mul_pos bp dp) vp order
  rw [Nat.cast_mul,Nat.mul_assoc] at ord
  have prod := mul_le_mul_of_nonneg_right near (density_pos A (a*v))
  have middle : (1-η)*density A (a*v)≤density A (b*(d*v)) :=
    (mul_le_mul_left bd).mp (by nlinarith)
  have cap := mul_le_mul_of_nonneg_left (density_bound A B3 (a*v)) ep
  linarith

private theorem upper_smooth_bound (A : Set ℕ) (B3 : NtupleCondition A 3) (d a b v : ℕ)
    (dp : 0<d) (ap : 0<a) (bp : 0<b) (vp : 0<v) (η : ℝ) (ep : 0≤η)
    (near : (a:ℝ)≤(1+η)*((b:ℝ)*d)) (order : b*d≤a) :
    density A (b*(d*v))≤density A (a*v)+6*η := by
  have bd : (0:ℝ)<(b:ℝ)*d := by exact_mod_cast Nat.mul_pos bp dp
  have ord := order_scaled A (b*d) a v (Nat.mul_pos bp dp) ap vp order
  rw [Nat.cast_mul,Nat.mul_assoc] at ord
  have prod := mul_le_mul_of_nonneg_right near (density_pos A (a*v))
  have middle : density A (b*(d*v))≤(1+η)*density A (a*v) :=
    (mul_le_mul_left bd).mp (by nlinarith)
  have cap := mul_le_mul_of_nonneg_left (density_bound A B3 (a*v)) ep
  linarith

end Erdos41.TwoDilationCounting
#print axioms Erdos41.TwoDilationCounting.stable_smooth
