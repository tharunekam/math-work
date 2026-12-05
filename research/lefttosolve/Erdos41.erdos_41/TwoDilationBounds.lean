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
def FamilyDrift (sets : ℕ→Set ℕ) (g : ℕ→ℕ) (k s : ℕ) :=
  Tendsto (fun v => density (sets v) (s*(k*g v))-density (sets v) (k*g v)) atTop (𝓝 0)

abbrev DriftOn (A : Set ℕ) (g : ℕ→ℕ) (k s : ℕ) := FamilyDrift (fun _ => A) g k s

theorem stable_from_smooth_family (sets : ℕ→Set ℕ) (B3 : ∀n,NtupleCondition (sets n) 3)
    (g : ℕ→ℕ) (positive : ∀ᶠ v : ℕ in atTop,0<g v)
    (smooth : ∀s k : ℕ,Smooth s → 0<k → FamilyDrift sets g k s) (d : ℕ) (dp : 0<d) :
    Tendsto (fun v => density (sets v) (d*g v)-density (sets v) (g v)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let η := min (ε/16) (1/2:ℝ)
  have ηp : 0<η := lt_min (by positivity) (by norm_num)
  have ηsmall : η≤ε/16 := min_le_left _ _
  have ηhalf : η≤1/2 := min_le_right _ _
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  obtain ⟨a,b,sa,sb,lowa,higha⟩ := SmoothDilationRatios.between ((1-η)*(d:ℝ)) d
    (mul_pos (by linarith) dr) (by nlinarith [mul_pos ηp dr])
  obtain ⟨p,q,sp,sq,lowp,highp⟩ := SmoothDilationRatios.between (d:ℝ) ((1+η)*(d:ℝ))
    dr (by nlinarith [mul_pos ηp dr])
  have br : (0:ℝ)<b := by exact_mod_cast smooth_pos sb
  have qr : (0:ℝ)<q := by exact_mod_cast smooth_pos sq
  have lower : (1-η)*((b:ℝ)*d)≤a := by
    have h := (lt_div_iff₀ br).mp lowa
    nlinarith
  have upper : (p:ℝ)≤(1+η)*((q:ℝ)*d) := by
    have h := (div_lt_iff₀ qr).mp highp
    nlinarith
  have left_order : a≤b*d := by
    have h := (div_lt_iff₀ br).mp higha
    exact_mod_cast (show (a:ℝ)≤(b:ℝ)*(d:ℝ) by linarith)
  have right_order : q*d≤p := by
    have h := (lt_div_iff₀ qr).mp lowp
    exact_mod_cast (show (q:ℝ)*(d:ℝ)≤(p:ℝ) by linarith)
  have rho : (0:ℝ)<ε/8 := by positivity
  have near (s k : ℕ) (hs : Smooth s) (kp : 0<k) :
      ∀ᶠ v : ℕ in atTop, -(ε/8)<density (sets v) (s*(k*g v))-density (sets v) (k*g v) ∧
        density (sets v) (s*(k*g v))-density (sets v) (k*g v)<ε/8 := by
    exact (smooth s k hs kp).eventually (Ioo_mem_nhds (neg_lt_zero.mpr rho) rho)
  filter_upwards [near a 1 sa (by decide),near b d sb dp,
    near p 1 sp (by decide),near q d sq dp,positive] with v ha hb hp hq vpos
  simp only [Nat.one_mul] at ha hp
  have lower_bound := lower_smooth_bound (sets v) (B3 v) d a b (g v) dp (smooth_pos sa) (smooth_pos sb)
    (by omega) η ηp.le lower left_order
  have upper_bound := upper_smooth_bound (sets v) (B3 v) d p q (g v) dp (smooth_pos sp) (smooth_pos sq)
    (by omega) η ηp.le upper right_order
  change dist (density (sets v) (d*g v)-density (sets v) (g v)) 0<ε
  rw [Real.dist_eq,sub_zero,abs_lt]
  obtain ⟨al,ah⟩ := ha
  obtain ⟨bl,bh⟩ := hb
  obtain ⟨pl,ph⟩ := hp
  obtain ⟨ql,qh⟩ := hq
  constructor <;> linarith

theorem stable_from_smooth_on (A : Set ℕ) (B3 : NtupleCondition A 3)
    (g : ℕ→ℕ) (positive : ∀ᶠ v : ℕ in atTop,0<g v)
    (smooth : ∀s k : ℕ,Smooth s → 0<k → DriftOn A g k s) (d : ℕ) (dp : 0<d) :
    Tendsto (fun v => density A (d*g v)-density A (g v)) atTop (𝓝 0) :=
  stable_from_smooth_family (fun _ => A) (fun _ => B3) g positive smooth d dp

/-- Two multiplicatively independent multipliers imply stability at every
fixed integer dilation of the counting function. -/
theorem stable_everywhere (A : Set ℕ) (B3 : NtupleCondition A 3)
    (two : StableAt A 2) (three : StableAt A 3) (d : ℕ) (dp : 0<d) : StableAt A d := by
  apply stable_from_smooth_on A B3 (fun v => v) (eventually_ge_atTop 1) _ d dp
  intro s k hs kp
  have t := stable_smooth two three s hs
  change Tendsto (fun v : ℕ => density A (s*v)-density A v) atTop (𝓝 0) at t
  exact t.comp (mul_cofinal k kp)

/-- A two-dilation sufficient condition for the exact upstream counting
conclusion; in fact the entire normalized sequence tends to zero. -/
theorem full_zero (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (two : StableAt A 2) (three : StableAt A 3) :
    Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  CubicCountInterpolation.full_zero_of_stability A h_triple (stable_everywhere A h_triple two three)

theorem liminf_zero (A : Set ℕ) (h_triple : NtupleCondition A 3)
    (two : StableAt A 2) (three : StableAt A 3) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 :=
  (full_zero A h_triple two three).liminf_eq

end Erdos41.TwoDilationCounting
#print axioms Erdos41.TwoDilationCounting.stable_smooth
#print axioms Erdos41.TwoDilationCounting.stable_everywhere
#print axioms Erdos41.TwoDilationCounting.full_zero
#print axioms Erdos41.TwoDilationCounting.liminf_zero
