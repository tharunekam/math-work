import SingerOneGap
import SingerFourierPair
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compactly supported signed cumulative densities for the nine cyclic lags. -/

open MeasureTheory Set
open scoped BigOperators

namespace W91.SingerCumulativeLags

open W91.SingerCyclicLags W91.SingerSmoothedLags W91.SingerCyclicDeficit
open W91.SingerSignedDensity W91.SingerOneGap W91.SingerCDFTransport W91.SingerFourierPair

variable {k M : ℕ} [NeZero k] [NeZero M]

/-- The comparison law of mass j is Lebesgue measure on one interval. -/
noncomputable def window (j : ℕ) : ℝ → ℝ := (Ioc (1/2) ((j:ℝ)+1/2)).indicator (fun _ => 1)

noncomputable def signed (p : ZMod k → ZMod M) (j : ℕ) (x : ℝ) : ℝ :=
  (∑ h : Fin j, lagDensity p (h.val+1) x)-window j x

noncomputable def D (p : ZMod k → ZMod M) (j : ℕ) := cumulative (signed p j) 0

/-- One support statement works simultaneously for the actual lag densities. -/
theorem lag_support {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (hn : ((k:ℝ)/M)/2 ≤ 1/20000000) (hg : ∀ i, rawGap p i ≤ 3/2+1/10000)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 9) (x : ℝ) (hx : x ∉ Ioc 0 16) :
    lagDensity p j x=0 := by
  apply lagDensity_zero_outside hp (by omega) (3/2+1/10000) hg j (by omega) x
  intro hm
  apply hx
  have hs : 0 ≤ (k:ℝ)/M := by positivity
  have h₁ : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : (j:ℝ) ≤ 9 := by exact_mod_cast hj'
  constructor
  · linarith [hm.1,mul_le_mul_of_nonneg_right h₁ hs]
  · linarith [hm.2]

private theorem lag_integrable (p : ZMod k → ZMod M) (j : ℕ) : Integrable (lagDensity p j) :=
  density_integrable _ _ _

private theorem lag_nonneg (p : ZMod k → ZMod M) (j : ℕ) (x : ℝ) : 0 ≤ lagDensity p j x :=
  density_nonneg (fun i => distance p i j) ((k:ℝ)/M) (by positivity) x

private theorem window_integrable (j : ℕ) : Integrable (window j) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem signed_integrable (p : ZMod k → ZMod M) (j : ℕ) : Integrable (signed p j) :=
  (integrable_finsetSum Finset.univ (fun h _ => lag_integrable p (h.val+1))).sub (window_integrable j)

private theorem window_support {j : ℕ} (hj : j ≤ 9) (x : ℝ) (hx : x ∉ Ioc 0 16) : window j x=0 := by
  apply Set.indicator_of_notMem
  intro h
  apply hx
  have hJ : (j:ℝ) ≤ 9 := by exact_mod_cast hj
  exact ⟨(by norm_num : (0:ℝ)<1/2).trans h.1,by linarith [h.2]⟩

private theorem local_integral (f : ℝ → ℝ) (hs : ∀ x, x ∉ Ioc 0 16 → f x=0) :
    (∫ x in 0..16, f x)=∫ x, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 16)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hs

private theorem window_mass (j : ℕ) : (∫ x, window j x)=(j:ℝ) := by
  unfold window
  rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le (by linarith
    [show (0:ℝ) ≤ (j:ℝ) by positivity]),smul_eq_mul]
  ring

private theorem window_moment (j : ℕ) : (∫ x, x*window j x)=(j:ℝ)*((j:ℝ)+1)/2 := by
  have he : (fun x : ℝ => x*window j x)=(Ioc (1/2) ((j:ℝ)+1/2)).indicator (fun x => x) := by
    funext x
    by_cases h : x ∈ Ioc (1/2) ((j:ℝ)+1/2) <;> simp [window,h]
  rw [he,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (by linarith
    [show (0:ℝ) ≤ (j:ℝ) by positivity]),integral_id]
  ring

private theorem consecutive (j : ℕ) : (∑ h : Fin j, ((h.val:ℝ)+1))=(j:ℝ)*((j:ℝ)+1)/2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ,ih]
    ring

/-- Both the signed mass and its first moment vanish on the same closed span. -/
theorem signed_moments {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (hn : ((k:ℝ)/M)/2 ≤ 1/20000000) (hg : ∀ i, rawGap p i ≤ 3/2+1/10000)
    (j : ℕ) (hj : j ≤ 9) :
    (∫ x in 0..16, signed p j x)=0 ∧ (∫ x in 0..16, x*signed p j x)=0 := by
  have hl (h : Fin j) : ∀ x, x ∉ Ioc 0 16 → lagDensity p (h.val+1) x=0 :=
    lag_support hp hk hn hg (by omega) (by omega)
  have hI (h : Fin j) : IntervalIntegrable (lagDensity p (h.val+1)) volume 0 16 :=
    (lag_integrable p _).intervalIntegrable
  have hW := (window_integrable j).intervalIntegrable (a := 0) (b := 16)
  have hS : IntervalIntegrable (fun x => ∑ h : Fin j, lagDensity p (h.val+1) x) volume 0 16 :=
    (integrable_finsetSum Finset.univ (fun h _ => lag_integrable p (h.val+1))).intervalIntegrable
  have hX (h : Fin j) : IntervalIntegrable (fun x => x*lagDensity p (h.val+1) x) volume 0 16 :=
    (hI h).continuousOn_mul continuousOn_id
  have h₁ (h : Fin j) : (∫ x in 0..16, lagDensity p (h.val+1) x)=1 :=
    (local_integral _ (hl h)).trans (lag_mass p _)
  have h₂ (h : Fin j) : (∫ x in 0..16, x*lagDensity p (h.val+1) x)=(h.val:ℝ)+1 := by
    rw [local_integral _ (fun x hx => by rw [hl h x hx,mul_zero])]
    simpa only [Nat.cast_add,Nat.cast_one] using lag_first_moment hp (h.val+1) (by omega)
  have hw₀ := (local_integral _ (window_support hj)).trans (window_mass j)
  have hw₁ : (∫ x in 0..16, x*window j x)=(j:ℝ)*((j:ℝ)+1)/2 :=
    (local_integral _ (fun x hx => by rw [window_support hj x hx,mul_zero])).trans (window_moment j)
  constructor
  · unfold signed
    rw [intervalIntegral.integral_sub hS hW,intervalIntegral.integral_finsetSum (fun h _ => hI h),hw₀]
    simp only [h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_self]
  · unfold signed
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hS.continuousOn_mul continuousOn_id) (hW.continuousOn_mul continuousOn_id)]
    simp only [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun h _ => hX h),hw₁]
    simp only [h₂,consecutive,sub_self]

private theorem window_cumulative (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxj : x ≤ (j:ℝ)+1/2) :
    cumulative (window j) 0 x=max (x-1/2) 0 := by
  have he : Ioc 0 x ∩ Ioc (1/2) ((j:ℝ)+1/2)=Ioc (1/2) x := by
    ext z
    constructor
    · intro h; exact ⟨h.2.1,h.1.2⟩
    · intro h; exact ⟨⟨(by norm_num : (0:ℝ)<1/2).trans h.1,h.2⟩,⟨h.1,h.2.trans hxj⟩⟩
  unfold cumulative window
  rw [intervalIntegral.integral_of_le hx,setIntegral_indicator measurableSet_Ioc,he,
    setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_one]

theorem D_left (p : ZMod k → ZMod M) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxj : x ≤ (j:ℝ)+1/2) :
    D p j x=(∑ h : Fin j, cumulative (lagDensity p (h.val+1)) 0 x)-max (x-1/2) 0 := by
  have hS : Integrable (fun z => ∑ h : Fin j, lagDensity p (h.val+1) z) :=
    integrable_finsetSum Finset.univ (fun h _ => lag_integrable p (h.val+1))
  change (∫ z in 0..x, (∑ h : Fin j, lagDensity p (h.val+1) z)-window j z)=_
  rw [intervalIntegral.integral_sub hS.intervalIntegrable (window_integrable j).intervalIntegrable,
    intervalIntegral.integral_finsetSum (fun h _ => (lag_integrable p (h.val+1)).intervalIntegrable)]
  exact congrArg (fun z : ℝ => (∑ h : Fin j, cumulative (lagDensity p (h.val+1)) 0 x)-z)
    (window_cumulative j hx hxj)

theorem D_continuous (p : ZMod k → ZMod M) (j : ℕ) : Continuous (D p j) :=
  intervalIntegral.continuous_primitive (fun _ _ => (signed_integrable p j).intervalIntegrable) 0

theorem D_ac (p : ZMod k → ZMod M) (j : ℕ) : AbsolutelyContinuousOnInterval (D p j) 0 16 :=
  (signed_integrable p j).intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)

theorem D_left_zero (p : ZMod k → ZMod M) (j : ℕ) : D p j 0=0 := by simp [D,cumulative]

/-- The paired Fourier integral is bounded directly by the L¹ norm of the cumulative difference. -/
theorem paired_actual {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (hn : ((k:ℝ)/M)/2 ≤ 1/20000000) (hg : ∀ i, rawGap p i ≤ 3/2+1/10000)
    (j : ℕ) (hj : j ≤ 9) (A B t θ : ℝ) :
    |∫ x in 0..16, (A*Real.cos (t*x+θ)-B*Real.cos (t*x+θ-t))*signed p j x| ≤
    (|t| * Real.sqrt (A^2-2*A*B*Real.cos t+B^2))*(∫ x in 0..16, |D p j x|) := by
  have hI : IntervalIntegrable (signed p j) volume 0 16 := (signed_integrable p j).intervalIntegrable
  have hrepl : (∫ x in 0..16, (A*Real.cos (t*x+θ)-B*Real.cos (t*x+θ-t))*signed p j x)=
      ∫ x in 0..16, (A*Real.cos (t*x+θ)-B*Real.cos (t*x+θ-t))*deriv (D p j) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hI.ae_hasDerivAt_integral] with x hx hmem
    have he : deriv (D p j) x=signed p j x := (hx (uIoc_subset_uIcc hmem) 0 (by simp)).deriv
    rw [he]
  rw [hrepl]
  exact paired_cosine_error (D p j) (D_continuous p j) (by norm_num) (D_ac p j)
    (D_left_zero p j) (signed_moments hp hk hn hg j hj).1 A B t θ

noncomputable def noise : ℝ := 1/20000000
noncomputable def excess : ℝ := 1/10000+noise
noncomputable def cut : ℝ := 7/12

private noncomputable def positiveBase (p : ZMod k → ZMod M) (x : ℝ) : ℝ :=
  max (cumulative (lagDensity p 1) 0 x-unitCDF (1/2) x) 0

private theorem F_cont (p : ZMod k → ZMod M) (j : ℕ) : Continuous (cumulative (lagDensity p j) 0) :=
  intervalIntegral.continuous_primitive (fun _ _ => (lag_integrable p j).intervalIntegrable) 0

private theorem positiveBase_cont (p : ZMod k → ZMod M) : Continuous (positiveBase p) := by
  unfold positiveBase unitCDF
  exact ((F_cont p 1).sub (continuous_const.min ((continuous_id.sub continuous_const).max continuous_const))).max
    continuous_const

private theorem base_truncated {p : ZMod k → ZMod M}
    (hcomp : Comparison (lagDensity p 1) excess cut (oneGapDeficit p))
    {v : ℝ} (hv : 0 ≤ v) (hvb : v ≤ 3/2+excess) :
    (∫ x in 0..v, positiveBase p x) ≤ excess := by
  have hcont := positiveBase_cont p
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (3/2+excess))] positiveBase p :=
    Filter.Eventually.of_forall (fun _ => le_max_right _ _)
  exact (intervalIntegral.integral_mono_interval le_rfl hv hvb hnn (hcont.intervalIntegrable _ _)).trans
    hcomp.positive_area

private theorem D_split (p : ZMod k → ZMod M) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3/2) :
    D p (n+1) x=(cumulative (lagDensity p 1) 0 x-unitCDF (1/2) x)+
      ∑ h : Fin n, cumulative (lagDensity p (h.val+2)) 0 x := by
  have hxJ : x ≤ ((n+1:ℕ):ℝ)+1/2 := by push_cast; linarith [show (0:ℝ) ≤ (n:ℝ) by positivity]
  rw [D_left p (n+1) hx hxJ,Fin.sum_univ_succ]
  unfold unitCDF
  rw [min_eq_right (max_le (by linarith : x-1/2 ≤ 1) zero_le_one)]
  change (cumulative (lagDensity p 1) 0 x+(∑ h : Fin n, cumulative (lagDensity p (h.val+2)) 0 x))-
    max (x-1/2) 0=_
  ring

private theorem cdf_Iic (f : ℝ → ℝ) (hz : ∀ x, x ≤ 0 → f x=0) (q : ℝ) (hq : 0 ≤ q) :
    cumulative f 0 q=∫ x in Iic q, f x := by
  have hout (x : ℝ) (hx : x ∉ Ioc 0 q) : (Iic q).indicator f x=0 := by
    by_cases h : x ≤ q
    · rw [Set.indicator_of_mem (show x ∈ Iic q from h), hz x (le_of_not_gt (fun hh => hx ⟨hh,h⟩))]
    · exact Set.indicator_of_notMem h _
  calc
    _ = ∫ x in Ioc 0 q, f x := intervalIntegral.integral_of_le hq
    _ = ∫ x in Ioc 0 q, (Iic q).indicator f x := setIntegral_congr_fun measurableSet_Ioc
      (fun _ hx => (Set.indicator_of_mem hx.2 _).symm)
    _ = ∫ x, (Iic q).indicator f x := setIntegral_eq_integral_of_forall_compl_eq_zero hout
    _ = _ := integral_indicator measurableSet_Iic

private theorem D_shape {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (hS : IsSidon (Set.range p)) (hsize : M ≤ k^2)
    (hn : ((k:ℝ)/M)/2 ≤ noise) (hg : ∀ i, rawGap p i ≤ 3/2+1/10000)
    (j : ℕ) (hj : j ≤ 9) (v : ℝ) (hv : 1/2 < v) :
    (∫ x in 0..16, D p j x)=0 ∧ AntitoneOn (D p j) (Icc v ((j:ℝ)+1/2)) ∧
      ∀ x ∈ Icc ((j:ℝ)+1/2) 16, D p j x ≤ 0 := by
  have hi := signed_integrable p j
  have hm := signed_moments hp hk hn hg j hj
  have hend : D p j 16=0 := hm.1
  have hstep (x y : ℝ) : D p j x+(∫ z in x..y, signed p j z)=D p j y :=
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable
  refine ⟨?_,?_,?_⟩
  · have hh := primitive_area (signed p j) hi 16
    change (∫ x in 0..16, D p j x)=16*D p j 16-(∫ x in 0..16, x*signed p j x) at hh
    simpa only [hend,hm.2,mul_zero,sub_zero] using hh
  · intro x hx y hy hxy
    have hsign : (∫ z in x..y, signed p j z) ≤ 0 := by
      calc
        _ ≤ ∫ _ in x..y, (0:ℝ) := by
          apply intervalIntegral.integral_mono_on hxy hi.intervalIntegrable intervalIntegrable_const
          intro z hz
          have hmem : z ∈ Ioc (1/2) ((j:ℝ)+1/2) := ⟨hv.trans_le (hx.1.trans hz.1),hz.2.trans hy.2⟩
          change (∑ h : Fin j, lagDensity p (h.val+1) z)-(Ioc (1/2) ((j:ℝ)+1/2)).indicator (fun _ : ℝ => (1:ℝ)) z ≤ 0
          rw [Set.indicator_of_mem hmem]
          exact sub_nonpos.mpr (sum_lagDensity_le_one hp hS j (by omega) hsize z)
        _ = 0 := by simp
    linarith [hstep x y]
  · intro x hx
    have hsign : 0 ≤ ∫ z in x..16, signed p j z := by
      calc
        0 = ∫ _ in x..16, (0:ℝ) := by simp
        _ ≤ _ := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hx.2 intervalIntegrable_const hi.intervalIntegrable
          intro z hz
          have hnot : z ∉ Ioc (1/2) ((j:ℝ)+1/2) := fun h => (not_lt_of_ge h.2) (hx.1.trans_lt hz.1)
          change 0 ≤ (∑ h : Fin j, lagDensity p (h.val+1) z)-(Ioc (1/2) ((j:ℝ)+1/2)).indicator (fun _ : ℝ => (1:ℝ)) z
          rw [Set.indicator_of_notMem hnot,sub_zero]
          exact Finset.sum_nonneg (fun h _ => lag_nonneg p (h.val+1) z)
    linarith [hstep x 16]

/-- The first cumulative transport cost uses the one-gap area alone. -/
theorem first_l1 {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (hS : IsSidon (Set.range p)) (hsize : M ≤ k^2)
    (hn : ((k:ℝ)/M)/2 ≤ noise) (hg : ∀ i, rawGap p i ≤ 3/2+1/10000) :
    (∫ x in 0..16, |D p 1 x|) ≤ 2*excess := by
  have hcomp := actual_one_gap hp (by omega) hS hsize hn hg
  obtain ⟨ha,hm,ht⟩ := D_shape hp hk hS hsize hn hg 1 (by decide) (3/2) (by norm_num)
  have hmid : AntitoneOn (D p 1) (Icc (3/2) (3/2)) := by convert hm using 1 <;> norm_num
  have htail : ∀ x ∈ Icc (3/2) 16, D p 1 x ≤ 0 := by convert ht using 1 <;> norm_num
  have hleft : (∫ x in 0..(3/2:ℝ), max (D p 1 x) 0) ≤ excess := by
    calc
      _ = ∫ x in 0..(3/2:ℝ), positiveBase p x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ)≤3/2)] at hx
        simpa [positiveBase] using
          congrArg (fun z : ℝ => max z 0) (D_split p 0 hx.1 hx.2)
      _ ≤ _ := base_truncated hcomp (by norm_num) (by norm_num [excess,noise])
  have hh := cdf_abs_area_le (D p 1) (D_continuous p 1) (l := 0) (c := 3/2) (b := 3/2)
    (r := 16) (A := excess) (H := 0) le_rfl (by norm_num) le_rfl ha hleft hmid
    (htail _ ⟨le_rfl,by norm_num⟩) htail
  simpa only [sub_self,mul_zero,add_zero] using hh

noncomputable def hingeTerm (α : ℝ) (s : ℕ) : ℝ :=
  (cut/((s:ℝ)/2-noise))*((s:ℝ)*α)

noncomputable def tailTerm (α : ℝ) (s : ℕ) : ℝ :=
  ((s:ℝ)*α)/((s:ℝ)/2-noise-cut)

noncomputable def leftBudget (α : ℝ) (n : ℕ) : ℝ :=
  excess+∑ h : Fin n, hingeTerm α (h.val+2)

noncomputable def heightBudget (α : ℝ) (n : ℕ) : ℝ :=
  (excess-α)/(cut-(1/2+excess))-excess+∑ h : Fin n, tailTerm α (h.val+2)

/-- All higher cumulative transport bounds use the same actual one-gap shortfall.
The argument n counts the number of lags after the second. -/
theorem later_l1 {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (hS : IsSidon (Set.range p)) (hsize : M ≤ k^2)
    (hn : ((k:ℝ)/M)/2 ≤ noise) (hg : ∀ i, rawGap p i ≤ 3/2+1/10000)
    (n : ℕ) (hJ : n+2 ≤ 9) :
    (∫ x in 0..16, |D p (n+2) x|) ≤ 2*(leftBudget (oneGapDeficit p) (n+1)+
      (((n+2:ℕ):ℝ)+1/2-cut)*heightBudget (oneGapDeficit p) (n+1)) := by
  let α := oneGapDeficit p
  let s (h : Fin (n+1)) := h.val+2
  let F (h : Fin (n+1)) := cumulative (lagDensity p (s h)) 0
  have hc : (0:ℝ) ≤ cut := by norm_num [cut]
  have hc15 : cut ≤ 3/2 := by norm_num [cut]
  have hJ₂ : (2:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ n+2)
  have hJ₉ : ((n+2:ℕ):ℝ) ≤ 9 := by exact_mod_cast hJ
  have hr₂ (h : Fin (n+1)) : 2 ≤ s h := by dsimp [s]; omega
  have hr₉ (h : Fin (n+1)) : s h ≤ 9 := by dsimp [s]; omega
  have hrR (h : Fin (n+1)) : (2:ℝ) ≤ (s h:ℝ) := by exact_mod_cast hr₂ h
  have hcomp : Comparison (lagDensity p 1) excess cut α := actual_one_gap hp (by omega) hS hsize hn hg
  have hcut (h : Fin (n+1)) : cut < (s h:ℝ)/2-noise := by
    dsimp [cut,noise]; linarith [hrR h]
  have hz (h : Fin (n+1)) (x : ℝ) (hx : x ≤ 0) : lagDensity p (s h) x=0 :=
    lag_support hp hk hn hg (by have := hr₂ h; omega) (hr₉ h) x (fun hm => (not_lt_of_ge hx) hm.1)
  have hshort (h : Fin (n+1)) : (∫ x in Iic cut, lagDensity p (s h) x) ≤ tailTerm α (s h) ∧
      (∫ x, max (cut-x) 0*lagDensity p (s h) x) ≤ hingeTerm α (s h) :=
    short_lag_integrals hp (s h) (by have := hr₂ h; omega) (by have := hr₉ h; omega) hn hc (hcut h)
  have hP (h : Fin (n+1)) : F h cut ≤ tailTerm α (s h) :=
    (cdf_Iic _ (hz h) cut hc).trans_le (hshort h).1
  have hL (h : Fin (n+1)) : (∫ x in 0..cut, F h x) ≤ hingeTerm α (s h) :=
    (hinge_primitive _ (lag_integrable p _) (hz h) cut hc).symm.trans_le (hshort h).2
  have hF (h : Fin (n+1)) : Continuous (F h) := F_cont p _
  have hFsum : Continuous (fun x => ∑ h : Fin (n+1), F h x) :=
    continuous_finsetSum Finset.univ (fun h _ => hF h)
  have hsum_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ∑ h : Fin (n+1), F h x :=
    Finset.sum_nonneg (fun h _ => intervalIntegral.integral_nonneg hx (fun z _ => lag_nonneg p (s h) z))
  have hleft : (∫ x in 0..cut, max (D p (n+2) x) 0) ≤ leftBudget α (n+1) := by
    calc
      _ ≤ ∫ x in 0..cut, positiveBase p x+∑ h : Fin (n+1), F h x := by
        apply intervalIntegral.integral_mono_on hc
          (((D_continuous p (n+2)).max continuous_const).intervalIntegrable _ _)
          (((positiveBase_cont p).add hFsum).intervalIntegrable _ _)
        intro x hx
        rw [D_split p (n+1) hx.1 (hx.2.trans hc15)]
        apply max_le
        · exact add_le_add_right (le_max_left _ _) _
        · exact add_nonneg (le_max_right _ _) (hsum_nn hx.1)
      _ = (∫ x in 0..cut, positiveBase p x)+∑ h : Fin (n+1), ∫ x in 0..cut, F h x := by
        rw [intervalIntegral.integral_add ((positiveBase_cont p).intervalIntegrable _ _)
          (hFsum.intervalIntegrable _ _),intervalIntegral.integral_finsetSum (fun h _ => (hF h).intervalIntegrable _ _)]
      _ ≤ _ := add_le_add (base_truncated hcomp hc (by norm_num [cut,excess,noise]))
        (Finset.sum_le_sum (fun h _ => hL h))
  have hheight : D p (n+2) cut ≤ heightBudget α (n+1) := by
    rw [D_split p (n+1) hc hc15]
    have hun : unitCDF (1/2) cut=cut-1/2 := by norm_num [unitCDF,cut]
    rw [hun]
    exact add_le_add hcomp.unshifted_height (Finset.sum_le_sum (fun h _ => hP h))
  have hfirst : α ≤ tailTerm α 2 := by
    change α ≤ 2*α/((2:ℝ)/2-noise-cut)
    apply (le_div_iff₀ (by norm_num [noise,cut])).mpr
    dsimp [noise,cut]
    linarith [hcomp.deficit_nonneg]
  have hsingle : tailTerm α 2 ≤ ∑ h : Fin (n+1), tailTerm α (s h) := by
    have hterms (h : Fin (n+1)) : 0 ≤ tailTerm α (s h) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hcomp.deficit_nonneg) (sub_nonneg.mpr (hcut h).le)
    exact Finset.single_le_sum (fun h _ => hterms h) (Finset.mem_univ (0 : Fin (n+1)))
  have hrect : excess-α ≤ (excess-α)/(cut-(1/2+excess)) := by
    apply (le_div_iff₀ (by norm_num [cut,excess,noise])).mpr
    have hh : cut-(1/2+excess) ≤ 1 := by norm_num [cut,excess,noise]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hcomp.deficit_le)
  have hNN : 0 ≤ heightBudget α (n+1) := by
    change 0 ≤ (excess-α)/(cut-(1/2+excess))-excess+∑ h : Fin (n+1), tailTerm α (s h)
    linarith
  obtain ⟨harea,hmono,htail⟩ := D_shape hp hk hS hsize hn hg (n+2) hJ cut (by norm_num [cut])
  exact cdf_abs_area_le (D p (n+2)) (D_continuous p (n+2)) (l := 0) (c := cut)
    (b := ((n+2:ℕ):ℝ)+1/2) (r := 16) (by linarith) (by linarith) hNN harea hleft hmono hheight htail

end W91.SingerCumulativeLags
