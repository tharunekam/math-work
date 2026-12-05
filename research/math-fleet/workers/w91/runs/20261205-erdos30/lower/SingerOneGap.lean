import SingerCyclicDeficit
import SingerSignedDensity

/-! Comparison of a bounded one-gap law to a translated interval of length one. -/

open MeasureTheory Set
open scoped BigOperators

namespace W91.SingerOneGap

open W91.SingerSignedDensity W91.SingerCDFTransport W91.SingerCyclicDeficit
open W91.SingerCyclicLags W91.SingerSmoothedLags

/-- Cumulative distribution of a unit-length interval, including its flat tails. -/
noncomputable def unitCDF (a x : ℝ) : ℝ := min 1 (max (x-a) 0)

/-- On [0, 3/2+e] the shifted interval CDF is the positive part of x−(1/2+e). -/
noncomputable def shiftedDifference (f : ℝ → ℝ) (e x : ℝ) : ℝ :=
  cumulative f 0 x - max (x-(1/2+e)) 0

structure Comparison (f : ℝ → ℝ) (e c α : ℝ) : Prop where
  deficit_nonneg : 0 ≤ α
  deficit_le : α ≤ e
  shifted_nonneg : ∀ x ∈ Icc 0 (3/2+e), 0 ≤ shiftedDifference f e x
  shifted_area : (∫ x in 0..(3/2+e), shiftedDifference f e x)=e
  shifted_height : shiftedDifference f e c ≤ (e-α)/(c-(1/2+e))
  positive_area : (∫ x in 0..(3/2+e), max (cumulative f 0 x-unitCDF (1/2) x) 0) ≤ e
  unshifted_height : cumulative f 0 c-(c-1/2) ≤ (e-α)/(c-(1/2+e))-e

/-- The integrated primitive of an integrable density, with its endpoint term. -/
theorem primitive_area (f : ℝ → ℝ) (hf : Integrable f) (q : ℝ) :
    (∫ x in 0..q, cumulative f 0 x)=q*cumulative f 0 q-(∫ x in 0..q, x*f x) := by
  let F := cumulative f 0
  have hI (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have hAC : AbsolutelyContinuousOnInterval F 0 q :=
    (hI 0 q).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hid : ContDiff ℝ 1 (fun x : ℝ => x) := contDiff_id
  have hparts := hid.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hAC
  have hd (x : ℝ) : deriv (fun z : ℝ => z) x=1 := (hasDerivAt_id x).deriv
  have hrepl : (∫ x in 0..q, x*deriv F x)=∫ x in 0..q, x*f x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hI 0 q).ae_hasDerivAt_integral] with x hx hmem
    have he : deriv F x=f x := (hx (uIoc_subset_uIcc hmem) 0 (by simp)).deriv
    rw [he]
  change (∫ x in 0..q, x*deriv F x)=q*F q-0*F 0-
    ∫ x in 0..q, deriv (fun z : ℝ => z) x*F x at hparts
  simp only [hrepl,zero_mul,sub_zero,hd,one_mul] at hparts
  change (∫ x in 0..q, F x)=q*F q-(∫ x in 0..q, x*f x)
  linarith

/-- A left shortfall integral equals the area under the CDF up to its threshold. -/
theorem hinge_primitive (f : ℝ → ℝ) (hf : Integrable f)
    (hzero : ∀ x, x ≤ 0 → f x=0) (q : ℝ) (hq : 0 ≤ q) :
    (∫ x, max (q-x) 0*f x)=∫ x in 0..q, cumulative f 0 x := by
  have hout (x : ℝ) (hx : x ∉ Ioc 0 q) : max (q-x) 0*f x=0 := by
    by_cases h : 0 < x
    · have hn : q < x := lt_of_not_ge (fun hh => hx ⟨h,hh⟩)
      rw [max_eq_right (by linarith : q-x ≤ 0),zero_mul]
    · rw [hzero x (le_of_not_gt h),mul_zero]
  have hI : IntervalIntegrable f volume 0 q := hf.intervalIntegrable
  calc
    _ = ∫ x in Ioc 0 q, max (q-x) 0*f x := (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
    _ = ∫ x in Ioc 0 q, (q-x)*f x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      rw [max_eq_left (sub_nonneg.mpr hx.2)]
    _ = ∫ x in 0..q, (q-x)*f x := (intervalIntegral.integral_of_le hq).symm
    _ = q*cumulative f 0 q-(∫ x in 0..q, x*f x) := by
      simp only [sub_mul,intervalIntegral.integral_sub (hI.const_mul q) (hI.continuousOn_mul continuousOn_id),
        intervalIntegral.integral_const_mul,cumulative]
    _ = _ := (primitive_area f hf q).symm

private theorem unit_ramp_area {a b : ℝ} (ha : 0 ≤ a) (hb : b=a+1) :
    (∫ x in 0..b, max (x-a) 0)=1/2 := by
  have hac : a ≤ b := by linarith
  have hcont : Continuous (fun x : ℝ => max (x-a) 0) := by fun_prop
  have hleft : (∫ x in 0..a, max (x-a) 0)=0 := by
    calc
      _ = ∫ _ in 0..a, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ha] at hx
        exact max_eq_right (sub_nonpos.mpr hx.2)
      _ = 0 := by simp
  have hright : (∫ x in a..b, max (x-a) 0)=1/2 := by
    calc
      _ = ∫ x in a..b, x-a := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hac] at hx
        exact max_eq_left (sub_nonneg.mpr hx.1)
      _ = 1/2 := by
        rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
          integral_id,intervalIntegral.integral_const,smul_eq_mul,hb]
        ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 a (μ := volume)) (hcont.intervalIntegrable a b)
  linarith

/-- The one-gap area and height follow from mass, mean, height, and support of f. -/
theorem compare_one_gap (f : ℝ → ℝ) (hf : Integrable f) {e c : ℝ} (he : 0 ≤ e)
    (hac : 1/2+e < c) (hcb : c ≤ 3/2+e)
    (hprob : (∫ x, f x)=1) (hmean : (∫ x, x*f x)=1)
    (hpos : ∀ x, 0 ≤ f x) (hcap : ∀ x, f x ≤ 1)
    (hsupp : ∀ x, x ∉ Ioc 0 (3/2+e) → f x=0) :
    Comparison f e c (∫ x, max (1/2-x) 0*f x) := by
  let a : ℝ := 1/2+e
  let b : ℝ := 3/2+e
  let F := cumulative f 0
  let D := shiftedDifference f e
  let α : ℝ := ∫ x, max (1/2-x) 0*f x
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : b=a+1 := by dsimp [a,b]; ring
  have hab : a ≤ b := by linarith
  have h0b : 0 ≤ b := ha.trans hab
  have hI (u v : ℝ) : IntervalIntegrable f volume u v := hf.intervalIntegrable
  have hF : Continuous F := intervalIntegral.continuous_primitive hI 0
  have hD : Continuous D := hF.sub ((continuous_id.sub continuous_const).max continuous_const)
  have hstep (x y : ℝ) : F x+(∫ z in x..y, f z)=F y :=
    intervalIntegral.integral_add_adjacent_intervals (hI 0 x) (hI x y)
  have hmass : F b=1 := by
    change (∫ x in 0..b, f x)=1
    rw [intervalIntegral.integral_of_le h0b,setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,hprob]
  have hmom : (∫ x in 0..b, x*f x)=1 := by
    rw [intervalIntegral.integral_of_le h0b]
    have hz (x : ℝ) (hx : x ∉ Ioc 0 b) : x*f x=0 := by rw [hsupp x hx,mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,hmean]
  have hinc (x y : ℝ) (hxy : x ≤ y) : F y-F x ≤ y-x := by
    have hn := intervalIntegral.integral_mono_on (μ := volume) hxy (hI x y)
      (intervalIntegrable_const (c := (1:ℝ))) (fun z _ => hcap z)
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hn
    linarith [hstep x y]
  have hDpos (x : ℝ) (hx : x ∈ Icc 0 b) : 0 ≤ D x := by
    have hFx : 0 ≤ F x := intervalIntegral.integral_nonneg hx.1 (fun z _ => hpos z)
    have htail := hinc x b hx.2
    change 0 ≤ F x-max (x-a) 0
    apply sub_nonneg.mpr
    exact max_le (by linarith) hFx
  have hmono : AntitoneOn D (Icc a c) := by
    intro x hx y hy hxy
    change F y-max (y-a) 0 ≤ F x-max (x-a) 0
    rw [max_eq_left (sub_nonneg.mpr hy.1),max_eq_left (sub_nonneg.mpr hx.1)]
    linarith [hinc x y hxy]
  have harea : (∫ x in 0..b, D x)=e := by
    change (∫ x in 0..b, F x-max (x-a) 0)=e
    have hM : Continuous (fun x : ℝ => max (x-a) 0) := by fun_prop
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hM.intervalIntegrable _ _),
      unit_ramp_area ha hb]
    have hfarea := primitive_area f hf b
    change (∫ x in 0..b, F x)=b*F b-(∫ x in 0..b, x*f x) at hfarea
    rw [hmass,hmom,mul_one] at hfarea
    dsimp [b] at hfarea ⊢
    linarith
  have hαeq : (∫ x in 0..(1/2:ℝ), D x)=α := by
    calc
      _ = ∫ x in 0..(1/2:ℝ), F x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
        change F x-max (x-a) 0=F x
        have hxa : x ≤ a := hx.2.trans (by dsimp [a]; linarith)
        rw [max_eq_right (sub_nonpos.mpr hxa),sub_zero]
      _ = α := (hinge_primitive f hf (fun x hx => hsupp x (fun h => (not_lt_of_ge hx) h.1))
        (1/2) (by norm_num)).symm
  have hhalfa : (1/2:ℝ) ≤ a := by dsimp [a]; linarith
  have hleft : α ≤ ∫ x in 0..a, D x := by
    have hn := intervalIntegral.integral_nonneg (μ := volume) hhalfa
      (fun x hx => hDpos x ⟨(by norm_num : (0:ℝ)≤1/2).trans hx.1,hx.2.trans hab⟩)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hD.intervalIntegrable 0 (1/2) (μ := volume)) (hD.intervalIntegrable (1/2) a)
    linarith
  have hheight : D c ≤ (e-α)/(c-a) := remaining_height D hD hac hcb hleft hmono
    (fun x hx => hDpos x ⟨(ha.trans hac.le).trans hx.1,hx.2⟩) harea.le
  have hcD := hDpos c ⟨ha.trans hac.le,hcb⟩
  have hαe : α ≤ e := by
    have hh := mul_nonneg hcD (sub_nonneg.mpr hac.le)
    linarith [(le_div_iff₀ (sub_pos.mpr hac)).mp hheight]
  refine ⟨integral_nonneg (fun x => mul_nonneg (le_max_right _ _) (hpos x)),
    hαe,hDpos,harea,hheight,?_,?_⟩
  · have hU : Continuous (fun x : ℝ => max (F x-unitCDF (1/2) x) 0) := by
      unfold unitCDF
      exact (hF.sub (continuous_const.min ((continuous_id.sub continuous_const).max continuous_const))).max
        continuous_const
    calc
      _ ≤ ∫ x in 0..b, D x := by
        apply intervalIntegral.integral_mono_on h0b (hU.intervalIntegrable _ _) (hD.intervalIntegrable _ _)
        intro x hx
        have hmodel : max (x-a) 0 ≤ unitCDF (1/2) x := by
          apply le_min
          · exact max_le (by linarith [hx.2]) zero_le_one
          · exact max_le_max_right (by linarith) 0
        change max (F x-unitCDF (1/2) x) 0 ≤ F x-max (x-a) 0
        exact max_le (sub_le_sub_left hmodel _) (hDpos x hx)
      _ = e := harea
  · change F c-(c-1/2) ≤ (e-α)/(c-a)-e
    change F c-max (c-a) 0 ≤ (e-α)/(c-a) at hheight
    rw [max_eq_left (sub_nonneg.mpr hac.le)] at hheight
    dsimp [a] at hheight ⊢
    linarith

/-- Concrete parameters of the ten-lag spacing test, applied to the actual one-gap density. -/
theorem actual_one_gap {k M : ℕ} [NeZero k] [NeZero M] {p : ZMod k → ZMod M}
    (hp : ordered p) (hk : 1 < k) (hS : IsSidon (Set.range p)) (hsize : M ≤ k^2)
    (hnoise : ((k:ℝ)/M)/2 ≤ 1/20000000)
    (hgap : ∀ i, rawGap p i ≤ 3/2+1/10000) :
    Comparison (lagDensity p 1) (1/10000+1/20000000) (7/12) (oneGapDeficit p) := by
  have hcap (x : ℝ) : lagDensity p 1 x ≤ 1 := by
    simpa using sum_lagDensity_le_one hp hS 1 hk hsize x
  have hpos (x : ℝ) : 0 ≤ lagDensity p 1 x :=
    density_nonneg (fun i => distance p i 1) ((k:ℝ)/M) (by positivity) x
  refine compare_one_gap (lagDensity p 1) (density_integrable _ _ _)
    (e := 1/10000+1/20000000) (c := 7/12) (by norm_num) (by norm_num) (by norm_num)
    (lag_mass p 1) ?_ hpos hcap ?_
  · simpa using lag_first_moment hp 1 hk
  · intro x hx
    apply lagDensity_zero_outside hp hk (3/2+1/10000) hgap 1 hk x
    intro hm
    apply hx
    have hs : 0 ≤ (k:ℝ)/M := by positivity
    norm_num only [Nat.cast_one,one_mul] at hm
    exact ⟨by linarith [hm.1],by linarith [hm.2]⟩

end W91.SingerOneGap
