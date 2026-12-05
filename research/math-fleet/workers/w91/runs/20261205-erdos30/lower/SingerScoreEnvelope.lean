import SingerCumulativeLags
import SingerStationaryLags

/-! Summation by parts for the ten-point weighted score on actual lag densities. -/

open MeasureTheory Set
open scoped BigOperators

namespace W91.SingerScoreEnvelope

open W91.SingerCyclicLags W91.SingerSmoothedLags W91.SingerCyclicDeficit
open W91.SingerCumulativeLags W91.SingerWeightedGram W91.SingerStationaryLags

def coefficient (j : ℕ) : ℝ :=
  match j with
  | 1 => 427
  | 2 => 378
  | 3 => 312
  | 4 => 238
  | 5 => 165
  | 6 => 102
  | 7 => 53
  | 8 => 20
  | 9 => 4
  | _ => 0

noncomputable def upperScore (t : ℝ) (W : ℕ → ℝ) : ℝ :=
  446-2*(Real.sqrt 3/t)*(427+378+312+238+165+102+53+20+4)+
    2*(∑ h : Fin 9, (|t| * Real.sqrt (coefficient (h.val+1)^2-
      2*coefficient (h.val+1)*coefficient (h.val+2)*Real.cos t+
      coefficient (h.val+2)^2))*W (h.val+1))

private noncomputable def test (t : ℝ) (j : ℕ) (x : ℝ) := Real.cos (t*x-t*(j:ℝ))

private theorem test_cont (t : ℝ) (j : ℕ) : Continuous (test t j) := by unfold test; fun_prop

private noncomputable def band (j : ℕ) : ℝ → ℝ :=
  (Ioc ((j:ℝ)-1/2) ((j:ℝ)+1/2)).indicator (fun _ => 1)

private theorem band_integrable (j : ℕ) : Integrable (band j) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact continuous_const.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem window_succ (j : ℕ) (x : ℝ) : window (j+1) x=window j x+band (j+1) x := by
  let l : ℝ := 1/2
  let m : ℝ := (j:ℝ)+1/2
  let r : ℝ := ((j+1:ℕ):ℝ)+1/2
  have hlm : l ≤ m := by dsimp [l,m]; linarith [show (0:ℝ) ≤ (j:ℝ) by positivity]
  have hmr : m ≤ r := by dsimp [m,r]; push_cast; linarith
  have hmid : ((j+1:ℕ):ℝ)-1/2=m := by dsimp [m]; push_cast; ring
  have hd : Disjoint (Ioc l m) (Ioc m r) := Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1)
  unfold window band
  rw [hmid]
  change (Ioc l r).indicator (fun _ : ℝ => (1:ℝ)) x=_
  rw [← Set.Ioc_union_Ioc_eq_Ioc hlm hmr,Set.indicator_union_of_disjoint hd]

private theorem signed_step {k M : ℕ} [NeZero k] [NeZero M] (p : ZMod k → ZMod M)
    (j : ℕ) (x : ℝ) : signed p (j+1) x-signed p j x=lagDensity p (j+1) x-band (j+1) x := by
  unfold signed
  rw [Fin.sum_univ_castSucc,window_succ]
  simp only [Fin.val_castSucc,Fin.val_last]
  ring

private theorem band_fourier (j : ℕ) (t : ℝ) : (∫ x, test t j x*band j x)=Real.sinc (t/2) := by
  have hb : band j=W91.SingerSmoothedLags.box 1 1 j := by simp [band,box,cell]
  unfold test
  rw [hb]
  simp only [sub_eq_add_neg]
  rw [W91.SingerUniformFourier.box_cosine 1 1 t (-(t*(j:ℝ))) (by norm_num) j]
  simp

private theorem sinc_exact : Real.sinc ((8*Real.pi/3)/2)= -Real.sqrt 3/(8*Real.pi/3) := by
  have h : (8*Real.pi/3)/2≠0 := by positivity
  have hs : Real.sin ((8*Real.pi/3)/2)= -(Real.sqrt 3/2) := by
    rw [show (8*Real.pi/3)/2=Real.pi/3+Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_three]
  rw [Real.sinc_of_ne_zero h,hs]
  field [Real.pi_ne_zero]

private theorem score_sum (v : ℕ → ℝ) :
    tenScore v=446+2*(∑ h : Fin 9, coefficient (h.val+1)*v (h.val+1)) := by
  norm_num [Fin.sum_univ_succ,tenScore,coefficient] <;> ring

private theorem coeff_sum : (∑ h : Fin 9, coefficient (h.val+1))=
    427+378+312+238+165+102+53+20+4 := by norm_num [Fin.sum_univ_succ,coefficient]

private theorem telescope (m : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (m (i+1) (i+1)-m (i+1) i)) =
    (∑ i ∈ Finset.range n, (m (i+1) (i+1)-m (i+2) (i+1)))+m (n+1) n-m 1 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

private noncomputable def mixed {k M : ℕ} [NeZero k] [NeZero M]
    (p : ZMod k → ZMod M) (t : ℝ) (i j : ℕ) : ℝ :=
  ∫ x in 0..16, (coefficient i*test t i x)*signed p j x

private noncomputable def actual {k M : ℕ} [NeZero k] [NeZero M]
    (p : ZMod k → ZMod M) (t : ℝ) (i : ℕ) : ℝ := ∫ x, test t i x*lagDensity p i x

private theorem global_is_local (f : ℝ → ℝ) (hs : ∀ x, x ∉ Ioc 0 16 → f x=0) :
    (∫ x, f x)=∫ x in 0..16, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 16),
    setIntegral_eq_integral_of_forall_compl_eq_zero hs]

private theorem band_support {j : ℕ} (hj₀ : 0 < j) (hj₁ : j ≤ 9) (x : ℝ)
    (hx : x ∉ Ioc 0 16) : band j x=0 := by
  apply Set.indicator_of_notMem
  intro hb
  have h₀ : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j from hj₀)
  have h₁ : (j:ℝ) ≤ 9 := by exact_mod_cast hj₁
  exact hx ⟨by linarith [hb.1],by linarith [hb.2]⟩

private theorem mixed_integrable {k M : ℕ} [NeZero k] [NeZero M]
    (p : ZMod k → ZMod M) (t : ℝ) (i j : ℕ) :
    IntervalIntegrable (fun x => (coefficient i*test t i x)*signed p j x) volume 0 16 :=
  (signed_integrable p j).intervalIntegrable.continuousOn_mul
    (continuous_const.mul (test_cont t i)).continuousOn

private theorem mixed_step {k M : ℕ} [NeZero k] [NeZero M] {p : ZMod k → ZMod M}
    (hp : ordered p) (hk : 9 < k) (hn : ((k:ℝ)/M)/2 ≤ noise)
    (hg : ∀ i, rawGap p i ≤ 3/2+1/10000) (t : ℝ) (j : ℕ) (hj : j+1 ≤ 9) :
    coefficient (j+1)*(actual p t (j+1)-Real.sinc (t/2))=
    mixed p t (j+1) (j+1)-mixed p t (j+1) j := by
  let m := j+1
  have hl (x : ℝ) (hx : x ∉ Ioc 0 16) : test t m x*lagDensity p m x=0 := by
    rw [lag_support hp hk hn hg (by dsimp [m]; omega) hj x hx,mul_zero]
  have hb (x : ℝ) (hx : x ∉ Ioc 0 16) : test t m x*band m x=0 := by
    rw [band_support (by dsimp [m]; omega) hj x hx,mul_zero]
  have hr : IntervalIntegrable (fun x => test t m x*lagDensity p m x) volume 0 16 :=
    (density_integrable (fun i => distance p i m) ((k:ℝ)/M) ((M:ℝ)/(k:ℝ)^2)).intervalIntegrable.continuousOn_mul
      (test_cont t m).continuousOn
  have hB : IntervalIntegrable (fun x => test t m x*band m x) volume 0 16 :=
    (band_integrable m).intervalIntegrable.continuousOn_mul (test_cont t m).continuousOn
  change coefficient m*((∫ x, test t m x*lagDensity p m x)-Real.sinc (t/2))=_
  rw [← band_fourier m t,global_is_local _ hl,global_is_local _ hb,← intervalIntegral.integral_sub hr hB,
    ← intervalIntegral.integral_const_mul]
  unfold mixed
  rw [← intervalIntegral.integral_sub (mixed_integrable p t m m) (mixed_integrable p t m j)]
  apply intervalIntegral.integral_congr
  intro x _
  have he := signed_step p j x
  change signed p m x-signed p j x=lagDensity p m x-band m x at he
  linear_combination -(coefficient m*test t m x)*he

private theorem mixed_pair_le {k M : ℕ} [NeZero k] [NeZero M] {p : ZMod k → ZMod M}
    (hp : ordered p) (hk : 9 < k) (hn : ((k:ℝ)/M)/2 ≤ noise)
    (hg : ∀ i, rawGap p i ≤ 3/2+1/10000) (t : ℝ) (j : ℕ) (hj : j ≤ 9) :
    mixed p t j j-mixed p t (j+1) j ≤
      (|t| * Real.sqrt (coefficient j^2-2*coefficient j*coefficient (j+1)*Real.cos t+
        coefficient (j+1)^2))*(∫ x in 0..16, |D p j x|) := by
  have hh := paired_actual hp hk hn hg j hj (coefficient j) (coefficient (j+1)) t (-(t*(j:ℝ)))
  apply le_trans (le_abs_self _) _
  have he : mixed p t j j-mixed p t (j+1) j=
      ∫ x in 0..16, (coefficient j*Real.cos (t*x+ -(t*(j:ℝ)))-
        coefficient (j+1)*Real.cos (t*x+ -(t*(j:ℝ))-t))*signed p j x := by
    unfold mixed
    rw [← intervalIntegral.integral_sub (mixed_integrable p t j j) (mixed_integrable p t (j+1) j)]
    apply intervalIntegral.integral_congr
    intro x _
    unfold test
    rw [show t*x-t*((j+1:ℕ):ℝ)=t*x+ -(t*(j:ℝ))-t by push_cast; ring,
      show t*x-t*(j:ℝ)=t*x+ -(t*(j:ℝ)) by ring]
    ring
  rw [he]
  exact hh

/-- The actual nonnegative ten-point score bounds the signed error envelope from below. -/
theorem actual_upperScore_nonneg {k M : ℕ} [NeZero k] [NeZero M] {p : ZMod k → ZMod M}
    (hp : ordered p) (hk : 9 < k) (_hS : IsSidon (Set.range p)) (_hsize : M ≤ k^2)
    (hn : ((k:ℝ)/M)/2 ≤ noise) (hg : ∀ i, rawGap p i ≤ 3/2+1/10000) :
    0 ≤ upperScore (8*Real.pi/3) (fun j => ∫ x in 0..16, |D p j x|) := by
  let t : ℝ := 8*Real.pi/3
  have htp : 0 ≤ t := by dsimp [t]; positivity
  have hangle : t*((k:ℝ)/M)/2 ≤ Real.pi := by
    calc
      _ = t*(((k:ℝ)/M)/2) := by ring
      _ ≤ t*noise := mul_le_mul_of_nonneg_left hn htp
      _ ≤ _ := by dsimp [t,noise]; linarith [Real.pi_pos]
  have hpsd : 0 ≤ tenScore (actual p t) :=
    smoothed_tenScore_nonneg hp hk t (by positivity) hangle
  have hzero : mixed p t 1 0=0 := by simp [mixed,signed,window]
  have hten : mixed p t 10 9=0 := by simp [mixed,coefficient]
  have hsummation :
      (∑ h : Fin 9, (mixed p t (h.val+1) (h.val+1)-mixed p t (h.val+1) h.val))=
      ∑ h : Fin 9, (mixed p t (h.val+1) (h.val+1)-mixed p t (h.val+2) (h.val+1)) := by
    simpa only [Finset.sum_range,show 9+1=10 by decide,hten,hzero,add_zero,sub_zero] using
      telescope (mixed p t) 9
  have herr : (∑ h : Fin 9, coefficient (h.val+1)*(actual p t (h.val+1)-Real.sinc (t/2))) ≤
      ∑ h : Fin 9, (|t| * Real.sqrt (coefficient (h.val+1)^2-
        2*coefficient (h.val+1)*coefficient (h.val+2)*Real.cos t+
        coefficient (h.val+2)^2))*(∫ x in 0..16, |D p (h.val+1) x|) := by
    calc
      _ = ∑ h : Fin 9, (mixed p t (h.val+1) (h.val+1)-mixed p t (h.val+1) h.val) :=
        Finset.sum_congr rfl (fun h _ => mixed_step hp hk hn hg t h.val (by omega))
      _ = ∑ h : Fin 9, (mixed p t (h.val+1) (h.val+1)-mixed p t (h.val+2) (h.val+1)) := hsummation
      _ ≤ _ := Finset.sum_le_sum (fun h _ => mixed_pair_le hp hk hn hg t (h.val+1) (by omega))
  have hdist : (∑ h : Fin 9, coefficient (h.val+1)*(actual p t (h.val+1)-Real.sinc (t/2))) =
      (∑ h : Fin 9, coefficient (h.val+1)*actual p t (h.val+1))-
      (∑ h : Fin 9, coefficient (h.val+1))*Real.sinc (t/2) := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [score_sum] at hpsd
  rw [hdist,coeff_sum,show Real.sinc (t/2)= -Real.sqrt 3/t from sinc_exact] at herr
  change 0 ≤ upperScore t _
  unfold upperScore
  linarith only [hpsd,herr]

end W91.SingerScoreEnvelope
