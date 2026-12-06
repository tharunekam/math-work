import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
import Mathlib

-- Credit: @tharunekam
/-!
A zero-free strip near the line of real part one controls the rightmost zeros.
Ingham's zero-density bound controls every remaining horizontal slice. Partitioning
those slices into intervals of width 1 / ceil(log x) bounds their total contribution
by a quarter of the short interval. Here the two margins are exactly 1/800 in the
density exponent and 1/2128 in the height exponent. The analytic estimates below
adapt @carterleffen's canonical Erdős 687 proof, source blob
1ed0f3d4a093f1457941130b286ca4496f2b0c12.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2_H2_R1

open Complex Real Filter Finset

/-- A Vinogradov-type zero-free strip at every fixed logarithmic strength. -/
def H1 : Prop :=
  ∀ K:ℝ,∃ afb:ℝ,∀ ρ:ℂ,riemannZeta ρ=0 → 0<ρ.re → afb ≤ |ρ.im| → 
    ρ.re ≤ 1-K*Real.log (Real.log |ρ.im|)/Real.log |ρ.im|

/-- The zero-density exponent furnished by the classical critical-line estimate. -/
def H2 : Prop :=
  ∃ B C : ℝ, ∀ σ T : ℝ, 2 ≤ T →
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C*T^(((133:ℝ)/50)*(1-σ))*Real.log T^B

lemma zero_re_lt_one {ρ:ℂ} (h:riemannZeta ρ=0):ρ.re<1:=by by_contra h'; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h') h
lemma finite_zeros (T:ℝ):({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T} : Set ℂ).Finite:=
 ((isCompact_closedBall (0:ℂ) (T+1)).inter_riemannZetaZeros_finite).subset λ ρ ⟨c,d,g⟩ ↦
  ⟨by rw[Metric.mem_closedBall,dist_zero_right]; have:=Complex.norm_le_abs_re_add_abs_im ρ; rw[abs_of_pos d] at this; linarith[zero_re_lt_one c],c⟩
lemma variation_of_complex_power {a b:ℝ} (q:0<a) (j:a ≤ b) {ρ:ℂ} (z:ρ≠0) (B:ρ.re ≤ 1):
  ‖((b:ℂ)^ρ-(a:ℂ)^ρ)/ρ‖ ≤ (b-a)*a^(ρ.re-1):=by
 have:=(convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ u k ↦ by simpa using (hasDerivAt_ofReal_cpow_const' (lt_of_lt_of_le q k.1).ne' (r:=ρ-1) (by intro h; apply z; linear_combination h)).hasDerivWithinAt)
  (λ u k ↦ by rw[Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le q k.1)]; simpa using Real.rpow_le_rpow_of_nonpos q k.1 (by linarith))
  (Set.left_mem_Icc.mpr j) (Set.right_mem_Icc.mpr j)
 rw[← sub_div,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at this; linarith
lemma weight_bound_of_slices (F:Finset ℂ) (m:ℂ → ℝ) (H:∀ ρ,0 ≤ m ρ) {x η:ℝ} (O:1 ≤ x) {J:ℕ} (K:0<J) (B:Real.log x ≤ J)
  (M:∀ ρ∈F,0 ≤ ρ.re∧ρ.re ≤ 1-η∧ρ.re<1):
  ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ Real.exp 1*∑ j∈(Finset.range J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   x^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ:=by
 classical
 have k:(0:ℝ)<J:=by exact_mod_cast K
 set A:=(Finset.range J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)
 set g:ℕ → ℂ → ℝ:=λ j ρ ↦ if (j:ℝ)/J ≤ ρ.re then Real.exp 1*(x^((j:ℝ)/J-1)*m ρ) else 0 with E
 have G:∀ j ρ,0 ≤ g j ρ:=λ j ρ ↦ by
  simp only[E]; split_ifs
  ·exact mul_nonneg (Real.exp_pos 1).le (mul_nonneg (by positivity) (H ρ))
  ·rfl
 have C:∀ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ j∈A,g j ρ:=λ ρ L ↦ by
  obtain ⟨S,hη,T⟩:=M ρ L
  set q:=⌊ρ.re*J⌋₊
  have N:(q:ℝ) ≤ ρ.re*J:=Nat.floor_le (by positivity)
  have Q:ρ.re*J<q+1:=Nat.lt_floor_add_one _
  have hσ:(q:ℝ)/J ≤ ρ.re:=by rw[div_le_iff₀ k]; linarith
  have hσ':ρ.re-(q:ℝ)/J ≤ 1/J:=by rw[sub_le_iff_le_add,← add_div,le_div_iff₀ k]; linarith
  have D:m ρ*x^(ρ.re-1) ≤ g q ρ:=by
   simp only[E,if_pos hσ]
   have P:x^(ρ.re-1)=x^(ρ.re-(q:ℝ)/J)*x^((q:ℝ)/J-1):=by rw[← Real.rpow_add (by linarith)]; ring_nf
   have R:x^(ρ.re-(q:ℝ)/J) ≤ Real.exp 1:=(Real.rpow_le_rpow_of_exponent_le O hσ').trans (by rw[Real.rpow_def_of_pos (by linarith),mul_one_div,Real.exp_le_exp,div_le_one k]; exact B)
   rw[P]; nlinarith[mul_le_mul_of_nonneg_right R (mul_nonneg (by positivity:0 ≤ x^((q:ℝ)/J-1)) (H ρ))]
  exact D.trans (Finset.single_le_sum (λ j _ ↦ G j ρ)
   (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast (show (q:ℝ)<J by nlinarith)),hσ.trans hη⟩))
 calc ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ ρ∈F,∑ j∈A,g j ρ:=Finset.sum_le_sum C
  _=∑ j∈A,∑ ρ∈F,g j ρ:=Finset.sum_comm
  _=_:=by rw[Finset.mul_sum]; exact Finset.sum_congr rfl λ j _ ↦ by rw[Finset.sum_filter,Finset.mul_sum,Finset.mul_sum]; exact Finset.sum_congr rfl λ ρ _ ↦ by simp only[E]; split_ifs <;> ring
theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H2 := by
 classical
 intro zeroFree density
 obtain ⟨B₀,C₀,hCD⟩ := density
 set A : ℝ := max ((133:ℝ)/50) 2
 set B := max B₀ 0
 set M := max C₀ 0
 have hA2 : 2 ≤ A := le_max_right _ _
 have Apos : 0 < A := by linarith
 set θ₁ : ℝ := 1329/2128
 set δ := 1-A*(1-θ₁)
 set K := (B+3)/δ
 have hδ : 0 < δ := by norm_num [δ,θ₁,A]
 have hθ₁ : (1:ℝ)/2 ≤ θ₁ ∧ θ₁ < 5/8 := by norm_num [θ₁]
 have ya:0 ≤ K:=div_nonneg (by linarith[le_max_right B₀ 0]) hδ.le
 obtain ⟨afb,azz⟩:=zeroFree K
 set U:=max afb (Real.exp (Real.exp 1))
 obtain ⟨xg,ajv,aah⟩:∃ xg:ℝ,0<xg∧∀ ρ∈{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ U},ρ.re ≤ 1-xg:=by
  set F:=(finite_zeros U).toFinset
  by_cases te:F.Nonempty
  ·obtain ⟨z,ñ,hmin⟩:=F.exists_min_image (λ ρ ↦ 1-ρ.re) te
   exact ⟨1-z.re,by linarith[zero_re_lt_one ((Set.Finite.mem_toFinset _).mp ñ).1],λ ρ hρ ↦ by linarith[hmin ρ ((Set.Finite.mem_toFinset _).mpr hρ)]⟩
  ·exact ⟨1,one_pos,λ ρ hρ ↦ absurd ⟨ρ,(Set.Finite.mem_toFinset _).mpr hρ⟩ te⟩
 have h1:Filter.Tendsto (λ T ↦ K*(Real.log (Real.log T)/Real.log T)) Filter.atTop (nhds 0):=by
  simpa using ((show Filter.Tendsto (λ u ↦ Real.log u/u) Filter.atTop (nhds 0) by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_log_atTop).const_mul K
 obtain ⟨ahp,ant⟩:=((h1.eventually (gt_mem_nhds ajv)).and (Filter.eventually_ge_atTop U)).exists_forall_of_atTop
 have hZ':∀ T ≥ ahp,∀ ρ∈{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},ρ.re ≤ 1-K*Real.log (Real.log T)/Real.log T:=λ T hT ρ ⟨awl,tu,um⟩ ↦ by
  obtain ⟨v7,hTT⟩:=ant T hT; rw[mul_div_assoc]
  by_cases wz:|ρ.im| ≤ U
  ·linarith[aah ρ ⟨awl,tu,wz⟩]
  ·push Not at wz
   have he:Real.exp (Real.exp 1) ≤ |ρ.im| :=(le_max_right _ _).trans wz.le
   have aej:Real.exp 1 ≤ Real.log |ρ.im| :=by rw[Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) he)]; exact he
   have aay:Real.log |ρ.im| ≤ Real.log T:=Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) he) um
   have:=mul_le_mul_of_nonneg_left (Real.log_div_self_antitoneOn (Set.mem_Ici.mpr aej) (Set.mem_Ici.mpr (aej.trans aay)) aay) ya
   have abh:=azz ρ awl tu ((le_max_left _ _).trans wz.le); rw[mul_div_assoc] at abh; linarith
 have ev := (Filter.eventually_ge_atTop (max 2 (Real.exp 1))).and
   ((tendsto_rpow_atTop (by norm_num [θ₁] : 0<(1:ℝ)-θ₁)).eventually_ge_atTop
     (max (max 2 ahp) (Real.exp (24*Real.exp 1*M+1))))
 obtain ⟨X,hX⟩:=ev.exists_forall_of_atTop
 rw[eventually_atTop]; refine ⟨max ⌈X⌉₊ 2,λ x hx ↦ ?_⟩
 have hxX:X ≤ (x:ℝ):=(Nat.le_ceil X).trans (by exact_mod_cast le_trans (le_max_left _ _) hx)
 obtain ⟨hxe,anx⟩:=hX (x:ℝ) hxX
 set k:ℝ:=(x:ℝ); set T:=k^(1-θ₁); set h:=k^((5:ℝ)/8)
 have a3v:2 ≤ k:=(le_max_left _ _).trans hxe; have Q:0<k:=by linarith
 have hT2:2 ≤ T:=((le_max_left _ _).trans (le_max_left _ _)).trans anx
 have awo:ahp ≤ T:=((le_max_right _ _).trans (le_max_left _ _)).trans anx
 have ua:0<T:=by linarith
 have hh0:0<h:=Real.rpow_pos_of_pos Q _
 have a8e:1 ≤ Real.log k:=by rw[Real.le_log_iff_exp_le Q]; exact (le_max_right _ _).trans hxe
 have as4:24*Real.exp 1*M+1 ≤ Real.log T:=by rw[Real.le_log_iff_exp_le ua]; exact (le_max_right _ _).trans anx
 have as9:0 ≤ M:=le_max_right _ _
 have apv:1 ≤ Real.log T:=by linarith[show 0 ≤ 24*Real.exp 1*M by positivity]
 have hLT:Real.log T=(1-θ₁)*Real.log k:=Real.log_rpow Q _
 set F:=(finite_zeros T).toFinset with hF; set m:ℂ → ℝ:=λ ρ ↦ (analyticOrderNatAt riemannZeta ρ:ℝ)
 set η:=K*Real.log (Real.log T)/Real.log T; set S:=∑ ρ∈F,m ρ*k^(ρ.re-1); set J:=⌈Real.log k⌉₊
 have a3y:(J:ℝ) ≤ 6*Real.log T:=by rw[hLT]; nlinarith[Nat.ceil_lt_add_one (show 0 ≤ Real.log k by linarith),show (1:ℝ)/3 ≤ 1-θ₁ by linarith]
 have hNj:∀ j∈(Finset.range J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   k^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ ≤ M*(1/Real.log T^3):=λ j hj ↦ by
  rw[Finset.mem_filter] at hj; set σ:ℝ:=(j:ℝ)/J
  have abi:σ ≤ 1:=div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_range.mp hj.1).le) (by positivity)
  have hN:=hCD σ T hT2
  have arl:{ρ:ℂ | riemannZeta ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}=↑(F.filter (λ ρ ↦ σ ≤ ρ.re)):=by
   ext ρ; simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, hF, Set.Finite.mem_toFinset]; tauto
  rw[arl,finsum_mem_coe_finset] at hN
  have hN':∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ M*(T^(A*(1-σ))*Real.log T^B):=hN.trans (by
   have hTA:T^(((133:ℝ)/50)*(1-σ)) ≤ T^(A*(1-σ)):=Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
   have hTB:Real.log T^B₀ ≤ Real.log T^B:=Real.rpow_le_rpow_of_exponent_le apv (le_max_left _ _)
   calc C₀*T^(((133:ℝ)/50)*(1-σ))*Real.log T^B₀ ≤ M*T^(((133:ℝ)/50)*(1-σ))*Real.log T^B₀:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    _ ≤ M*(T^(A*(1-σ))*Real.log T^B):=by rw[mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hTA hTB (by positivity) (by positivity)) as9)
  have anu:k^(σ-1)*T^(A*(1-σ))*Real.log T^B ≤ 1/Real.log T^3:=by
   set L:=Real.log (Real.log T) with hL
   have vc:0 ≤ L:=Real.log_nonneg apv
   have W:0<Real.log T:=by linarith
   have a3t:1/Real.log T^3=Real.exp (-(3*L)):=by rw[Real.exp_neg,← Real.exp_log W,← hL,← Real.exp_nat_mul]; push_cast; rw[one_div]
   rw[Real.rpow_def_of_pos Q,Real.rpow_def_of_pos ua,Real.rpow_def_of_pos W,← hL,← Real.exp_add,← Real.exp_add,a3t,Real.exp_le_exp]
   have h1:K*L ≤ (1-σ)*Real.log T:=by
    have:K*L/Real.log T ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith
    rwa[div_le_iff₀ W] at this
   have h2:0 ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith[div_nonneg (mul_nonneg ya vc) W.le]
   have h3:Real.log T ≤ Real.log k:=by rw[hLT]; nlinarith
   have h5:δ*(K*L) ≤ δ*((1-σ)*Real.log k):=mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 h2)) hδ.le
   have h6:δ*K=B+3:=by dsimp[K]; field_simp
   rw[hLT] at *; nlinarith
  calc k^(σ-1)*∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ k^(σ-1)*(M*(T^(A*(1-σ))*Real.log T^B)):=mul_le_mul_of_nonneg_left hN' (by positivity)
   _=M*(k^(σ-1)*T^(A*(1-σ))*Real.log T^B):=by ring
   _ ≤ M*(1/Real.log T^3):=mul_le_mul_of_nonneg_left anu as9
 have bdx:S ≤ 1/4:=by
  have hsum:=Finset.sum_le_sum hNj; rw[Finset.sum_const,nsmul_eq_mul] at hsum
  have awp:(((Finset.range J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)).card:ℝ) ≤ J:=by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hS1:S ≤ Real.exp 1*((J:ℝ)*(M*(1/Real.log T^3))):=
   (weight_bound_of_slices F m (λ _ ↦ Nat.cast_nonneg _) (by linarith) (Nat.ceil_pos.mpr (by linarith)) (Nat.le_ceil _)
    (λ ρ s8 ↦ let a:=(Set.Finite.mem_toFinset _).mp s8; ⟨a.2.1.le,hZ' T awo ρ a,zero_re_lt_one a.1⟩)).trans
   (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right awp (by positivity))) (Real.exp_pos 1).le)
  have hS2:Real.exp 1*((J:ℝ)*(M*(1/Real.log T^3))) ≤ 6*Real.exp 1*M/Real.log T^2:=
   (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a3y (by positivity)) (Real.exp_pos 1).le).trans (le_of_eq (by field_simp))
  have:6*Real.exp 1*M/Real.log T^2 ≤ 1/4:=by rw[div_le_iff₀ (by positivity)]; nlinarith[Real.exp_pos 1]
  linarith
 set Z:ℝ → ℂ:=λ y ↦ ∑ ρ∈F,(analyticOrderNatAt riemannZeta ρ:ℂ)*(y:ℂ)^ρ/ρ
 have awr:‖Z (k+h)-Z k‖ ≤ h*S:=by
  dsimp[Z]; rw[← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum λ ρ s8 ↦ ?_)
  have a:=(Set.Finite.mem_toFinset _).mp s8
  have hb:=variation_of_complex_power Q (by linarith:k ≤ k+h) (fun hz => (ne_of_gt a.2.1) (congrArg Complex.re hz)) (zero_re_lt_one a.1).le
  rw[show (analyticOrderNatAt riemannZeta ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ-(analyticOrderNatAt riemannZeta ρ:ℂ)*(k:ℂ)^ρ/ρ=
   (analyticOrderNatAt riemannZeta ρ:ℂ)*((((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ) by ring,norm_mul,Complex.norm_natCast]
  simp only[add_sub_cancel_left] at hb
  calc (m ρ)*‖(((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ‖ ≤ m ρ*(h*k^(ρ.re-1)):=mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
   _=h*(m ρ*k^(ρ.re-1)):=by ring
 have variation : ‖Z (k+h)-Z k‖ ≤ h/4 :=
  awr.trans (by nlinarith [mul_le_mul_of_nonneg_left bdx hh0.le])
 have same : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T} = ↑F := by
  simpa only [hF] using (Set.Finite.coe_toFinset (finite_zeros T)).symm
 have height : 1-θ₁ = (799:ℝ)/2128 := by norm_num [θ₁]
 change ‖(∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ k^((799:ℝ)/2128)},
     (analyticOrderNatAt riemannZeta ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ)-
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ k^((799:ℝ)/2128)},
     (analyticOrderNatAt riemannZeta ρ:ℂ)*(k:ℂ)^ρ/ρ)‖ ≤ h/4
 rw [← height]
 change ‖(∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T}, (analyticOrderNatAt riemannZeta ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ)-
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T}, (analyticOrderNatAt riemannZeta ρ:ℂ)*(k:ℂ)^ρ/ρ)‖ ≤ h/4
 rw [same, finsum_mem_coe_finset, finsum_mem_coe_finset]
 exact variation

end OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2_H2_R1
