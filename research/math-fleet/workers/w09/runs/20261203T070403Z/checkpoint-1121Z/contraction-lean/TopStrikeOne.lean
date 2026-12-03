import TopStrikeTwo
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace MO121687.TopHinge

open Finset

noncomputable def logMiss (g : ℕ) := (g:ℝ)*Real.log ((misses g:ℚ):ℝ)

private theorem logMiss_ge (g : ℕ) (hg : 40≤g) : logMiss 40 ≤ logMiss g := by
  have H (k : ℕ) : 40≤k → (misses 40)^40≤(misses k)^k := by
    intro hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (misses_self_pow_step n (by omega))
  have hp : (0:ℚ)<misses g := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1<g by omega)))
  apply Real.exp_le_exp.mp
  unfold logMiss
  rw [Real.exp_nat_mul, Real.exp_nat_mul,Real.exp_log (by norm_num [misses,hit]),
    Real.exp_log (by exact_mod_cast hp)]
  exact_mod_cast H g hg

/-- Joint scalar bound for any pair of tilted means T,Z with combined count
at least 39/20. The half-exponential tangent avoids differentiation. -/
theorem first_scalar (g : ℕ) (hg : 40≤g) (T Z : ℝ)
    (hT : T≤1) (hZ : Z≤1) (hW : 39/20≤2*T+Z) :
    (1-T)*(1-Z) ≤ Real.exp (logMiss g*(2*T+Z)) := by
  let W := 2*T+Z
  let c : ℝ := 39/20
  let a := logMiss 40
  have hW0 : c≤W := hW
  have hW1 : W≤3 := by dsimp [W]; linarith
  have ha : -(40:ℝ)/39 ≤ a := by
    have h := Real.log_le_sub_one_of_pos (x := (40:ℝ)/39) (by norm_num)
    rw [show (40:ℝ)/39=(39/40:ℝ)⁻¹ by norm_num, Real.log_inv] at h
    change -40/39 ≤ (40:ℝ)*Real.log (↑(misses 40):ℝ)
    norm_num [misses,hit] at h ⊢
    linarith
  have hhalf : (3-W)/(3-c) ≤ Real.exp (a*(W-c)/2) := by
    have ht := Real.add_one_le_exp (a*(W-c)/2)
    have hm := mul_nonneg (show 0≤a+40/39 by linarith) (sub_nonneg.mpr hW0)
    rw [show 3-c=(21:ℝ)/20 by norm_num [c]]
    apply (div_le_iff₀ (by norm_num)).mpr
    dsimp [c] at hm ht hW0 ⊢
    linarith only [hm,ht,hW0]
  have heq : Real.exp (a*c) = (39/40:ℝ)^78 := by
    have h : a*c = (78:ℕ)*Real.log ((39:ℝ)/40) := by norm_num [a,c,logMiss,misses,hit]; ring
    rw [h,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hs : ((3-W)/(3-c))^2 ≤ Real.exp (a*(W-c)) := by
    have hpos : 0 ≤ (3-W)/(3-c) := div_nonneg (sub_nonneg.mpr hW1) (by norm_num [c])
    have he := pow_le_pow_left₀ hpos hhalf 2
    rw [← Real.exp_nat_mul] at he
    calc
      _ ≤ _ := he
      _ = _ := by congr 1; push_cast; ring
  have hc : (3-c)^2/8 ≤ Real.exp (a*c) := by
    rw [heq]
    norm_num [c]
  calc
    _ ≤ (3-W)^2/8 := by dsimp [W]; nlinarith only [sq_nonneg (2*(1-T)-(1-Z))]
    _ = ((3-c)^2/8)*(((3-W)/(3-c))^2) := by norm_num [c]; ring
    _ ≤ Real.exp (a*c)*Real.exp (a*(W-c)) :=
      mul_le_mul hc hs (sq_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (a*W) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (logMiss_ge _ hg)
      (by dsimp [W]; linarith))

/-- Scalar comparison for a lower bound on the total tilted mean. -/
def FirstCurve (g : ℕ) (c : ℚ) := ∀ T Z : ℝ, T≤1 → Z≤1 → (c:ℝ)≤2*T+Z →
    (1-T)*(1-Z) ≤ Real.exp (logMiss g*(2*T+Z))

theorem large_first_curve (g : ℕ) (hg : 40≤g) : FirstCurve g (39/20) := by
  intro T Z hT hZ hW
  apply first_scalar g hg T Z hT hZ
  push_cast at hW
  exact hW

private def mass (I : Finset ℕ) (w f : ℕ → ℚ) := ∑ i ∈ I, w i*f i

private def numOne (I : Finset ℕ) (w f : ℕ → ℚ) (g : ℕ) :=
  ∑ i ∈ I, w i*f i*(1-(i:ℚ)/g)

private def denOne (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) :=
  ∑ i ∈ I, w i*f i*misses g^(a*i)

private theorem tilt_bound (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) (hg : 2≤g)
    (hw : ∀ i ∈ I, 0≤w i) (hf : ∀ i ∈ I, 0≤f i) (hI : ∀ i ∈ I, i≤g)
    (hfm : MonotoneOn f (I : Set ℕ)) (hw1 : ∑ i ∈ I, w i=1)
    (t : ℚ) (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hpos : 0<mass I w f) :
    ∃ T : ℚ, t≤T ∧ T≤1 ∧ numOne I w f g=mass I w f*(1-T) ∧
      (mass I w f:ℝ)*Real.exp (logMiss g*(a:ℝ)*(T:ℝ)) ≤ (denOne I w f g a:ℝ) := by
  let M := mass I w f
  let X := fun i : ℕ => (i:ℚ)/g
  let T := (∑ i ∈ I, w i*f i*X i)/M
  have hg' : (0:ℚ)<g := by positivity
  have hX (i : ℕ) (hi : i∈I) : X i≤1 := (div_le_one hg').mpr (by exact_mod_cast hI i hi)
  have hXm : Monotone X := fun _ _ hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hg'.le
  have hsum : ∑ i ∈ I, w i*f i*X i=M*T := by dsimp [T]; field_simp [ne_of_gt hpos,M]
  have hM : 0<M := hpos
  have ht' : t≤T := by
    have H := centered_mono_nonneg I w f X t hw hw1 ht hfm (hXm.monotoneOn _)
    simp_rw [mul_sub] at H
    rw [sum_sub_distrib,←sum_mul,hsum] at H
    change 0≤ M*T-M*t at H
    exact le_of_mul_le_mul_left (sub_nonneg.mp H) hM
  have hT : T≤1 := by
    apply le_of_mul_le_mul_left _ hM
    rw [←hsum,mul_one]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (mul_nonneg (hw i hi) (hf i hi)) (hX _ hi)
  refine ⟨T,ht',hT,?_,?_⟩
  · unfold numOne
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib]
    change M - (∑ i ∈ I, w i*f i*X i)=M-M*T
    rw [hsum]
  let C := logMiss g*(a:ℝ)
  have hp : 0<(misses g:ℚ) := sub_pos.mpr ((div_lt_one hg').mpr (by exact_mod_cast (show 1<g by omega)))
  have hpower (i : ℕ) : Real.exp (C*(X i:ℝ))=((misses g:ℚ):ℝ)^(a*i) := by
    have h : C*(X i:ℝ) = ((a*i:ℕ):ℝ)*Real.log ((misses g:ℚ):ℝ) := by
      dsimp [C,X,logMiss]
      push_cast
      field_simp
    rw [h,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hp)]
  have hj (i : ℕ) :
      Real.exp (C*(T:ℝ))*(1+C*((X i:ℝ)-T)) ≤ ((misses g:ℚ):ℝ)^(a*i) := by
    rw [←hpower,show C*(X i:ℝ)=C*(T:ℝ)+C*((X i:ℝ)-T) by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (C*((X i:ℝ)-T))]
  have H (i : ℕ) (hi : i∈I) := mul_le_mul_of_nonneg_left (hj i)
      (show 0≤((w i*f i:ℚ):ℝ) by exact_mod_cast mul_nonneg (hw i hi) (hf i hi))
  have H' := sum_le_sum H
  have hcenter : ∑ i ∈ I, w i*f i*(X i-T)=0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,hsum]
    change M*T-M*T=0
    ring
  have hcent' : ∑ i ∈ I, ((w i*f i:ℚ):ℝ)*((X i:ℝ)-T)=0 := by exact_mod_cast hcenter
  have hmass' : ∑ i ∈ I, ((w i*f i:ℚ):ℝ)=(M:ℝ) := by exact_mod_cast (rfl : (∑ i ∈ I,w i*f i)=M)
  have hid (i : ℕ) : ((w i*f i:ℚ):ℝ)*(Real.exp (C*T)*(1+C*((X i:ℝ)-T))) =
      ((w i*f i:ℚ):ℝ)*Real.exp (C*T) + (((w i*f i:ℚ):ℝ)*((X i:ℝ)-T))*(Real.exp (C*T)*C) := by ring
  simp_rw [hid] at H'
  rw [sum_add_distrib,←sum_mul,←sum_mul,hcent',hmass',zero_mul,add_zero] at H'
  calc
    _ ≤ _ := H'
    _ = _ := by unfold denOne; push_cast; rfl


private theorem num_bounds (I : Finset ℕ) (w f : ℕ → ℚ) (g : ℕ) (hg : 0<g)
    (hw : ∀ i ∈ I, 0≤w i) (hf : ∀ i ∈ I, 0≤f i) (hI : ∀ i ∈ I, i≤g) :
    0≤numOne I w f g ∧ numOne I w f g≤mass I w f := by
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (hf i hi))
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hI i hi)))
  · exact sum_le_sum fun i hi => mul_le_of_le_one_right (mul_nonneg (hw i hi) (hf i hi))
      (sub_le_self _ (by positivity))

private theorem den_nonneg (I : Finset ℕ) (w f : ℕ → ℚ) (g a : ℕ) (hg : 0<g)
    (hw : ∀ i ∈ I, 0≤w i) (hf : ∀ i ∈ I, 0≤f i) : 0≤denOne I w f g a :=
  sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hw i hi) (hf i hi)) (pow_nonneg (misses_nonneg _ hg) _)

private theorem pair_first_put (g : ℕ) (hg : 2≤g) (c : ℚ) (hcurve : FirstCurve g c) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : c≤2*t+z)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f h : ℕ → ℚ) (hf : ∀ i ∈ I, 0≤f i) (hh : ∀ j ∈ J, 0≤h j)
    (hfm : MonotoneOn f (I : Set ℕ)) (hhm : MonotoneOn h (J : Set ℕ)) :
    numOne I w f g*numOne J v h g ≤ denOne I w f g 2*denOne J v h g 1 := by
  have ⟨hn,hnu⟩ := num_bounds I w f g (by omega) hw hf hI
  have ⟨hn',hnu'⟩ := num_bounds J v h g (by omega) hv hh hJ
  have hd := den_nonneg I w f g 2 (by omega) hw hf
  have hd' := den_nonneg J v h g 1 (by omega) hv hh
  by_cases hM : 0<mass I w f
  swap
  · rw [show numOne I w f g=0 by linarith,zero_mul]
    exact mul_nonneg hd hd'
  by_cases hN : 0<mass J v h
  swap
  · rw [show numOne J v h g=0 by linarith,mul_zero]
    exact mul_nonneg hd hd'
  obtain ⟨T,hT0,hT1,hTn,hTd⟩ := tilt_bound I w f g 2 hg hw hf hI hfm hw1 t ht hM
  obtain ⟨Z,hZ0,hZ1,hZn,hZd⟩ := tilt_bound J v h g 1 hg hv hh hJ hhm hv1 z hz hN
  have hW : (c:ℝ)≤2*(T:ℝ)+Z := by
    have h : (c:ℝ) ≤ ((2*T+Z:ℚ):ℝ) := Rat.cast_le.mpr (by linarith)
    push_cast at h
    exact h
  have H := hcurve T Z (by exact_mod_cast hT1) (by exact_mod_cast hZ1) hW
  have hmn : (0:ℝ)≤(mass I w f:ℝ)*(mass J v h:ℝ) := by exact_mod_cast mul_nonneg hM.le hN.le
  have hc := mul_le_mul_of_nonneg_left H hmn
  have hmd : (0:ℝ) ≤ (denOne I w f g 2:ℝ) := by exact_mod_cast hd
  have hnd : (0:ℝ) ≤ (mass J v h:ℝ)*Real.exp (logMiss g*1*(Z:ℝ)) :=
    mul_nonneg (by exact_mod_cast hN.le) (Real.exp_pos _).le
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at hTd hZd
  have H' := mul_le_mul hTd hZd hnd hmd
  rw [hTn,hZn]
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  calc
    _ = ((mass I w f:ℝ)*(mass J v h:ℝ))*((1-T)*(1-Z)) := by ring
    _ ≤ _ := hc
    _ = ((mass I w f:ℝ)*Real.exp (logMiss g*2*(T:ℝ)))*
         ((mass J v h:ℝ)*Real.exp (logMiss g*1*(Z:ℝ))) := by
           rw [show logMiss g*(2*(T:ℝ)+Z)=logMiss g*2*T+logMiss g*1*Z by ring,Real.exp_add]
           ring
    _ ≤ _ := H'


/-- The first put on an independent pair with normalized means satisfying
the top-group count condition. Both one-dimensional tilted tests are allowed
to vary; the final tensor argument uses the actual increasing test f. -/
theorem first_put_of_curve (g : ℕ) (hg : 2≤g) (c : ℚ) (hcurve : FirstCurve g c) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : c≤2*t+z)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 1 := by
  let N := fun j => numOne I w (fun i => f i j) g
  let D := fun j => denOne I w (fun i => f i j) g 2
  let A := numOne J v D g
  let B := denOne J v D g 1
  let F := numOne J v N g
  have hg' : (0:ℚ)<g := by positivity
  have hp : (0:ℚ)<misses g := sub_pos.mpr ((div_lt_one hg').mpr (by exact_mod_cast (show 1<g by omega)))
  have hp' : misses g≤1 := sub_le_self _ (by unfold hit; positivity)
  have hn j hj := (num_bounds I w (fun i => f i j) g (by omega) hw (fun i hi => hf i hi j hj) hI).1
  have hd j hj := den_nonneg I w (fun i => f i j) g 2 (by omega) hw (fun i hi => hf i hi j hj)
  have hDm : MonotoneOn D (J : Set ℕ) := by
    intro j hj k hk hjk
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfj i hi hj hk hjk) (hw _ hi)) (pow_nonneg hp.le _)
  have hrow (j : ℕ) (hj : j∈J) : N j*A≤D j*B :=
    pair_first_put g hg c hcurve I J w v t z htz hw hv hw1 hv1 ht hz hI hJ
      (fun i => f i j) D (fun i hi => hf i hi j hj) hd (hfi j hj) hDm
  have hV (j : ℕ) (hj : j∈J) : 0≤v j*(1-(j:ℚ)/g) :=
    mul_nonneg (hv _ hj) (sub_nonneg.mpr ((div_le_one hg').mpr (by exact_mod_cast hJ j hj)))
  have fold (q : ℕ → ℚ) (c : ℚ) : numOne J v q g*c =
      ∑ j ∈ J, (q j*c)*(v j*(1-(j:ℚ)/g)) := by
    unfold numOne
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  have hab : F*A ≤ A*B := by
    change numOne J v N g*A ≤ numOne J v D g*B
    rw [fold,fold]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hrow j hj) (hV j hj)
  have hA : 0≤A := (num_bounds J v D g (by omega) hv hd hJ).1
  have hB : 0≤B := den_nonneg J v D g 1 (by omega) hv hd
  have hFB : F≤B := by
    by_cases hA' : 0<A
    · rw [mul_comm A B] at hab
      exact le_of_mul_le_mul_right hab hA'
    · have hzA : A=0 := by linarith
      have Hrow (j : ℕ) (hj : j∈J) : N j*misses g^(2*g)≤D j := by
        change (∑ i ∈ I, w i*f i j*(1-(i:ℚ)/g))*misses g^(2*g)≤_
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        have hm := mul_le_of_le_one_left (pow_nonneg hp.le (2*g))
          (sub_le_self 1 (show 0≤(i:ℚ)/g by positivity))
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i hi) (hf i hi j hj))
        exact hm.trans (pow_le_pow_of_le_one hp.le hp' (by have := hI i hi; omega))
      have H : F*misses g^(2*g)≤A := by
        change numOne J v N g*misses g^(2*g)≤numOne J v D g
        rw [fold]
        apply sum_le_sum
        intro j hj
        have h := mul_le_mul_of_nonneg_right (Hrow j hj) (hV j hj)
        calc
          _ ≤ _ := h
          _ = _ := by ring
      rw [hzA] at H
      exact (nonpos_of_mul_nonpos_left H (pow_pos hp _)).trans hB
  have he (j : ℕ) : (∑ i ∈ I, w i*f i j*putGap g (2*i+j) 0 i j 1) =
      D j*misses g^j-N j*(1-(j:ℚ)/g) := by
    simp_rw [putGap_one,pow_add]
    dsimp [D,N,denOne,numOne]
    rw [sum_mul,sum_mul,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [he,mul_sub]
  rw [sum_sub_distrib]
  have final : (∑ j ∈ J, v j*(D j*misses g^j))-(∑ j ∈ J, v j*(N j*(1-(j:ℚ)/g)))=B-F := by
    simp [B,F,numOne,denOne,mul_assoc]
  simp only [mul_sub] at final
  rw [final]
  exact sub_nonneg.mpr hFB


/-- Every degree of the q=0 local gain under any nonnegative increasing
exterior test and independent marginals with the stated means. -/
theorem qZero_grid_of_curves (g d : ℕ) (hg : 2≤g) (c : ℚ) (hcurve : FirstCurve g c) (hbounds : CallBounds g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (htz : c≤2*t+z) (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ×ℕ → ℚ) (hf : ∀ i ∈ I×ˢJ, 0≤f i) (hfm : MonotoneOn f (↑(I×ˢJ) : Set (ℕ×ℕ))) :
    0 ≤ ∑ x ∈ I×ˢJ, (w x.1*v x.2)*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2 := by
  apply localGap_nonneg_of_two_puts (I×ˢJ) (fun x => w x.1*v x.2) f g (3*g)
    (by omega) Prod.fst Prod.snd (fun x => 2*x.1+x.2)
    (fun _ _ => rfl) _ _ _ hf hfm _ d
  · intro x hx
    have ⟨hi,hj⟩ := mem_product.mp hx
    have := hI _ hi
    have := hJ _ hj
    omega
  · intro x _ y _ hxy
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hxy.1) hxy.2
  · intro x hx
    have ⟨hi,hj⟩ := mem_product.mp hx
    exact mul_nonneg (hw _ hi) (hv _ hj)
  · intro k hk F hF hFm
    let H := fun i j => F (i,j)
    have hHp (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : 0≤H i j :=
      hF _ (mem_product.mpr ⟨hi,hj⟩)
    have hHi (j : ℕ) (hj : j∈J) : MonotoneOn (fun i => H i j) (I : Set ℕ) := by
      intro i hi i' hi' hii
      exact hFm (mem_product.mpr ⟨hi,hj⟩) (mem_product.mpr ⟨hi',hj⟩) (Prod.mk_le_mk.mpr ⟨hii,le_rfl⟩)
    have hHj (i : ℕ) (hi : i∈I) : MonotoneOn (H i) (J : Set ℕ) := by
      intro j hj j' hj' hjj
      exact hFm (mem_product.mpr ⟨hi,hj⟩) (mem_product.mpr ⟨hi,hj'⟩) (Prod.mk_le_mk.mpr ⟨le_rfl,hjj⟩)
    have test : 0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * H i j * putGap g (2*i+j) 0 i j k := by
      rcases (by simpa using hk : k=1 ∨ k=2) with rfl | rfl
      · exact first_put_of_curve g hg c hcurve I J w v t z htz hw hv hw1 hv1 ht hzm hI hJ H hHp hHi hHj
      · exact second_put_of_bounds g hg hbounds I J w v t z yn hy hy' hz hw hv hw1 hv1 ht hzm hJ H hHp hHi hHj
    calc
      (0:ℚ) ≤ _ := test
      _ = _ := by
        rw [sum_product,sum_comm]
        apply sum_congr rfl
        intro j hj
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by dsimp [H]; ring

theorem large_first_put (g : ℕ) (hg : 40≤g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z : ℚ) (htz : 39/20≤2*t+z)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hz : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ → ℕ → ℚ) (hf : ∀ i ∈ I, ∀ j ∈ J, 0≤f i j)
    (hfi : ∀ j ∈ J, MonotoneOn (fun i => f i j) (I : Set ℕ))
    (hfj : ∀ i ∈ I, MonotoneOn (f i) (J : Set ℕ)) :
    0 ≤ ∑ j ∈ J, v j * ∑ i ∈ I, w i * f i j * putGap g (2*i+j) 0 i j 1 :=
  first_put_of_curve g (by omega) (39/20) (large_first_curve g hg) I J w v t z htz hw hv hw1 hv1
    ht hz hI hJ f hf hfi hfj

theorem large_qZero_grid (g d : ℕ) (hg : 40≤g) (I J : Finset ℕ) (w v : ℕ → ℚ)
    (t z yn : ℚ) (hy : 0≤yn) (hy' : yn≤1/40) (hz : z=2-2*t-2*yn)
    (hw : ∀ i ∈ I, 0≤w i) (hv : ∀ j ∈ J, 0≤v j)
    (hw1 : ∑ i ∈ I, w i=1) (hv1 : ∑ j ∈ J, v j=1)
    (ht : ∑ i ∈ I, w i*((i:ℚ)/g)=t) (hzm : ∑ j ∈ J, v j*((j:ℚ)/g)=z)
    (hI : ∀ i ∈ I, i≤g) (hJ : ∀ j ∈ J, j≤g)
    (f : ℕ×ℕ → ℚ) (hf : ∀ i ∈ I×ˢJ, 0≤f i) (hfm : MonotoneOn f (↑(I×ˢJ) : Set (ℕ×ℕ))) :
    0 ≤ ∑ x ∈ I×ˢJ, (w x.1*v x.2)*f x*localGap g (2*x.1+x.2) d 0 x.1 x.2 :=
  qZero_grid_of_curves g d (by omega) (39/20) (large_first_curve g hg) (call_bounds g hg)
    I J w v t z yn (by linarith) hy hy' hz hw hv hw1 hv1 ht hzm hI hJ f hf hfm

end MO121687.TopHinge

#print axioms MO121687.TopHinge.large_first_put
#print axioms MO121687.TopHinge.large_qZero_grid
