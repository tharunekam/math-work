import Mathlib

/-!
The underlying contour, zero-count and Dirichlet-polynomial arguments are from
@carterleffen's canonical Erdős 687 prime-gap proof (Git blob
1ed0f3d4a093f1457941130b286ca4496f2b0c12). The sharper critical-line exponent
is explicit throughout this adaptation. Every analytic premise of each transfer
is displayed as a theorem argument.
-/

open AnalyticOnNhd renaming sum_divisor_le → p8
open AntitoneOn renaming sum_le_integral → lx
open ArithmeticFunction renaming moebius → Ἤ,abs_moebius_le_one → 𝔧,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → ka,LSeriesSummable_moebius_iff → mf,vonMangoldt → ph,map_zero → ql
open Chebyshev renaming theta → 𝔳
open Complex renaming abs_im_le_norm → ň,norm_real → Ĺ,norm_le_abs_re_add_abs_im → Ἣ,abs_re_le_norm → ϡ,norm_conj → Ἂ,exp → ϙ,norm_cpow_eq_rpow_re_of_pos → ῠ,continuous_re → ό,norm_natCast → ὴ,cpow_def_of_ne_zero → ΐ,norm_deriv_le_of_forall_mem_sphere_norm_le → gu,exp_add → ῐ
open Complex renaming normSq_apply → Ή,normSq_eq_norm_sq → 𝔶,cpow_add → ᾯ,summable_one_div_nat_cpow → j7,ofReal_log → ῗ,exp_eq_one_iff → ke,re → Ἲ,mul_conj' → ῦ,ext → Ὥ,norm_I → ᾱ,norm_exp_ofReal_mul_I → k9,norm_intCast → 𝕼
open Complex renaming ofReal_cpow → 𝕻,conj_ofReal → lr,I → Ὠ,norm_le_of_forall_mem_frontier_norm_le → me,cpow_ne_zero_iff_of_exponent_ne_zero → mm,exp_zero → m1,exp_conj → m2,ofReal_natCast → m7,conj_I → n1,exp_nat_mul → n9,re_le_norm → ot,ofReal_exp → ou
open Complex renaming zero_cpow → o7,ofReal_re → o8,borelCaratheodory_zero → pg,norm_exp → p5,cpow_one → p6,re_tsum → qk,reCLM → rl,mem_reProdIm → r9
open Continuous renaming aestronglyMeasurable → kk
open ContinuousAt renaming continuousWithinAt → 𝕰,mul → p4
open ContinuousOn renaming intervalIntegrable → ᾦ,log → p3
open DifferentiableAt renaming differentiableWithinAt → ὼ,div → 𝖉,fun_sum → mj
open DifferentiableOn renaming diffContOnCl → i2,analyticOnNhd → pe
open DifferentiableWithinAt renaming sub → qr
open ENat renaming recTopCoe → 𝖀
open Equiv renaming Perm → Ἒ
open Filter renaming univ_mem → 𝔨
open Filter.Eventually renaming of_forall → Ż
open Fin renaming castAdd → Ἓ,natAdd → Ἐ,sum_univ_eq_sum_range → md,addCases → Ὲ
open Finset renaming mem_filter → ú,sum_congr → û,sum_le_sum → đ,sum_le_sum_of_subset_of_nonneg → Ŷ,mem_Icc → ē,sum_const → ķ,mul_sum → Ħ,range → Ĵ,mem_product → Ň,mem_range → ŏ,mem_coe → ŉ,card_le_card → Ž
open Finset renaming sum_nonneg → ŧ,card_le_card_of_injOn → Ἕ,mem_image → Ŧ,sum_add_distrib → ἁ,sum_fiberwise_of_maps_to → ὢ,Ico_add_one_right_eq_Icc → Ὡ,sum_range_succ → ἱ,sum_sub_distrib → Ἡ,sum_Ico_eq_sum_range → ᾅ,mem_image_of_mem → ὃ,sum_comm → ϱ,sum_product → ἦ
open Finset renaming sum_div → ϸ,card_le_mul_card_image → ᾭ,card_range → Ἥ,prod_pow_eq_pow_sum → 𝖂,sum_range_succ' → fq,mem_insert → Ἰ,sum_mul_sum → ὕ,sum_filter_add_sum_filter_not → gm,sum_mul → Ἱ,mem_Ico → Ἳ,sum_insert → έ,prod_ne_zero_iff → 𝕬
open Finset renaming prod_le_prod → 𝕳,card_product → ᾫ,card_univ → ύ,sum_filter → ᾛ,prod_univ_sum → Ῠ,range_subset_range → jn,card_filter → ῌ,sum_neg_distrib → 𝖈,card_biUnion_le → 𝔥,coe_filter → ῂ,mem_Ioo → ᾳ,mem_Ioc → ᾬ
open Finset renaming sum_empty → ῆ,single_le_sum → 𝖆,prod_nonneg → 𝕯,mem_biUnion → 𝕽,prod_const → 𝕴,prod_mul_distrib → my,mem_univ → 𝔭,card_filter_le → nh,sum_singleton → nw,mem_singleton → nx,filter_filter → ny,induction_on → n7
open Finset renaming card_eq_zero → n8,prod_insert → os,prod_congr → o6,sum_eq_sum_Ico_succ_bot → pd,sum_image → py,sum_apply → pz,mem_union → p0,filter_eq_empty_iff → qn,card_image_of_injOn → qo,sum_range_reflect → q4,subset_union_left → q5,Icc → 𝔫
open Finset renaming mem_powersetCard → rk,sum_range_sub' → r0,sum_range_sub → r6,filter_subset → r7,card_union_le → r8,range_eq_Ico → sw,Ioc_eq_empty → s0
open Fintype renaming piFinset → ϻ,mem_piFinset → ὲ,card_fin → ᾩ,card_piFinset → 𝔪,prod_ite_eq' → r5
open Function renaming Injective → 𝔤,comp → Ᾰ,support → 𝔯,mem_support → nv,uncurry → px
open Int renaming card_Icc → ᾴ,toNat_of_nonneg → ll,fract → Ὀ,toNat_natCast → 𝖃,emod_nonneg → 𝖁,emod_add_mul_ediv → nf,mul_ediv_cancel' → nr,lt_floor_add_one → nt,emod_lt_of_pos → oq,floor_le → pc,eq_zero_of_abs_lt_dvd → qx
open LSeries renaming term → ũ,term_of_ne_zero → rj,norm_term_eq → r4
open List renaming ofFn → Έ
open MeasureTheory renaming integral_const_mul → ov,setIntegral_const → o5
open MeromorphicOn renaming divisor → ş,divisor_apply → qh
open Metric renaming mem_closedBall → Ἑ
open Multiset renaming prod_X_sub_X_eq_sum_esymm → oe
open Nat renaming cast_nonneg → Ĝ,eq_zero_or_pos → ό,pow_le_pow_left → ἧ,log → Ī,ceil_lt_add_one → ἳ,gcd → į,mul_le_mul_left → Ὕ,le_ceil → Ϡ,pow_le_pow_right → ᾇ,mul_le_mul_right → ὺ,mul_le_mul → ἴ,mul_div_cancel' → ή
open Nat renaming le_of_dvd → ἵ,lt_floor_add_one → ᾨ,cast_sub → ὁ,find → ž,one_le_iff_ne_zero → Ὺ,log_mono_right → ᾣ,floor_le → ὦ,card_Icc → Ὤ,pos_of_dvd_of_pos → 𝔰,div_le_self → Ὴ,cast_analyticOrderNatAt → lk,one_le_div_iff → 𝖊
open Nat renaming lcm → Ἃ,cast_zero → mw,mem_divisors → 𝔷,lt_succ_iff → 𝔴,factorial_le_pow → nq,zero_le → ῑ,pow_log_le_self → n6,exists_prime_lt_and_le_two_mul → od,add_sub_cancel → oo,lt_succ_of_le → o3,gcd_dvd_right → o4,cast_mul → 𝖄
open Nat renaming gcd_dvd_left → pv,one_le_pow → qv,add_le_add → qw,le_floor → rv,cast_pow → rx,cast_one → ry,card_Ioc → rz,ceil → 𝔵
open Ne renaming symm → ᾆ
open Pi renaming zero_apply → om,add_apply → 𝕭,sub_apply → rt,neg_apply → ru
open Polynomial renaming roots_multiset_prod_X_sub_C → nk,X → rr
open Prod renaming ext → 𝕺
open Prod.mk renaming injEq → ὰ
open Real renaming log → Ñ,exp → Ù,sqrt → å,rpow_le_rpow_of_exponent_le → ĺ,norm_eq_abs → Ě,log_le_log → ĥ,log_nonneg → ĵ,exp_add → Į,exp_pos → ĳ,log_le_sub_one_of_pos → Ϲ,exp_le_exp → Ŏ,one_sub_inv_le_log_of_pos → ἠ
open Real renaming log_mul → Ļ,log_pow → ń,add_one_le_exp → ϓ,rpow_le_rpow_of_nonpos → Ὗ,pi → Ē,rpow_add → œ,rpow_def_of_pos → ἂ,rpow_natCast → ϊ,exp_nat_mul → Ο,rpow_pos_of_pos → Ἆ,sqrt_nonneg → ϒ,sqrt_le_sqrt → ϝ
open Real renaming rpow_le_rpow → ϲ,pi_pos → Ŗ,le_log_iff_exp_le → Ὣ,rpow_mul → Ε,rpow_nonneg → Ἀ,sin → ľ,log_pos → ϑ,rpow_le_one_of_one_le_of_nonpos → Ῡ,one_le_rpow → Ἠ,mul_rpow → Ϝ,rpow_one → Ϸ,sqrt_sq → ϰ
open Real renaming exp_log → ϛ,cos → Ő,sqrt_eq_rpow → Ἵ,mul_self_sqrt → ὧ,log_two_gt_d9 → ὠ,exp_one_lt_d9 → ὣ,sin_pos_of_pos_of_lt_pi → Ὰ,summable_nat_rpow → ᾤ,rpow_inv_natCast_pow → ΰ,log_div → ἥ,sqrt_pos → ὀ,rpow_neg → Ἶ
open Real renaming exp_one_gt_d9 → ᾢ,pi_gt_three → ᾝ,exp_le_one_iff → ῤ,pi_lt_four → ᾜ,circleAverage → ῖ,log_exp → ᾀ,le_sqrt_of_sq_le → 𝕵,exp_neg → ὸ,tsum_le_of_sum_range_le → lh,sq_sqrt → ᾲ,sqrt_mul → Ὶ,log_lt_iff_lt_exp → m6
open Real renaming log_le_rpow_div → np,one_rpow → oi,log_rpow → oj,rpow_neg_one → o2,pi_ne_zero → qd,one_le_exp → qe,zero_rpow → qu,rpow_sub → rg,log_natCast_nonneg → rh,div_rpow → ri,tendsto_log_atTop → rm,neg_one_le_sin → sv
open Set renaming mem_ofPred_eq → Ἄ,uIcc_of_le → Ἷ,Icc → ż,indicator_of_notMem → 𝔲,uIcc → ἇ,Ioc → Ἁ,indicator → Ύ,Ioc_subset_Icc_self → 𝖟,indicator_of_mem → nn,InjOn → ᾪ,mem_ofPred_eq → o1
open Set renaming MapsTo → 𝔦,mem_singleton_iff → rq
open Set.Finite renaming mem_toFinset → Ğ,coe_toFinset → rf
open Summable renaming of_nonneg_of_le → ὖ,tsum_le_tsum → 𝕱,of_norm_bounded → q0
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → ῒ,natCast_eq_zero_iff → qz
open intervalIntegral renaming integral_const_mul → ὥ,integral_of_le → ᾟ,norm_integral_le_of_norm_le → 𝕿,integral_mono_on → ᾼ,norm_integral_le_of_norm_le_const → gs,integral_add_adjacent_intervals → gz,integral_congr → 𝕷,integral_comp_neg → oc,integral_div → pk,integral_add → pl
alias î:=mul_le_mul_of_nonneg_left
alias ą:=mul_le_mul_of_nonneg_right
alias Ĉ:=pow_le_pow_left₀
alias ċ:=norm_nonneg
alias ħ:=div_le_div_iff₀
alias ĕ:=div_le_iff₀
alias ř:=div_le_div_of_nonneg_right
alias Ċ:=abs_of_pos
alias Ď:=mul_le_mul
alias Ş:=div_le_div_of_nonneg_left
alias Ϛ:=finsum_mem_eq_finite_toFinset_sum
alias Ξ:=differentiable_riemannZeta₁
alias ġ:=abs_of_nonneg
alias Ĥ:=le_div_iff₀
alias ĉ:=norm_mul
alias ğ:=le_max_left
alias ī:=le_trans
alias ū:=differentiableAt_id
alias Ģ:=mul_nonneg
alias Ņ:=dist_eq_norm
alias İ:=sub_ne_zero
alias ļ:=le_max_right
alias Ł:=nsmul_eq_mul
alias ὅ:=riemannZeta_ne_zero_of_one_le_re
alias ĩ:=sq_nonneg
alias ŀ:=norm_sum_le
alias ἕ:=abs_sub_abs_le_abs_sub
alias ĝ:=mul_one
alias Χ:=continuous_const
alias Ἴ:=one_div_le_one_div_of_le
alias Ś:=norm_add_le
alias ō:=div_le_one
alias Β:=one_le_pow₀
alias ĸ:=congrArg
alias ὄ:=pow_le_pow_iff_left₀
alias Ŕ:=abs_nonneg
alias Ũ:=norm_sub_le
alias Ἢ:=continuousOn_const
alias Ŝ:=add_le_add
alias Ķ:=pow_pos
alias Ū:=div_nonneg
alias ἰ:=lt_of_lt_of_le
alias ώ:=analyticOrderAt_eq_zero
alias ᾁ:=isOpen_compl_singleton
alias ύ:=smul_eq_mul
alias ὗ:=pow_le_pow_right₀
alias ά:=summable_nat_add_iff
alias ϋ:=mul_assoc
alias ᾡ:=norm_tsum_le_tsum_norm
alias Ŵ:=mul_comm
alias ś:=congrFun
alias Ϟ:=abs_of_neg
alias ί:=tendsto_const_nhds
alias Ἧ:=norm_pos_iff
alias Ὑ:=logDeriv_apply
alias Ῑ:=integrable_exp_neg_mul_sq
alias ų:=le_or_gt
alias ŵ:=add_zero
alias Œ:=one_mul
alias Α:=sub_self
alias ź:=norm_div
alias ŝ:=mul_pow
alias ϐ:=le_of_eq
alias ῢ:=mul_div_cancel_left₀
alias ᾮ:=div_eq_mul_one_div
alias 𝔩:=differentiableAt_riemannZeta
alias Ŭ:=mul_pos
alias ὂ:=abs_sub_comm
alias Ὢ:=mul_div_assoc
alias Ἇ:=norm_zero
alias ᾃ:=div_eq_mul_inv
alias ϟ:=zero_add
alias ώ:=one_div
alias 𝕾:=add_sub_cancel_left
alias ſ:=abs_neg
alias 𝖅:=intervalIntegrable_const
alias Ϻ:=sub_zero
alias ῄ:=mul_one_div_cancel
alias ῇ:=div_mul_eq_mul_div
alias ἶ:=pow_nonneg
alias ὤ:=mul_ne_zero
alias ῡ:=measurableSet_Ioi
alias ὡ:=le_abs_self
alias k7:=finsum_eq_sum_of_support_subset
alias ἲ:=norm_pow
alias lg:=le_of_mul_le_mul_left
alias ᾰ:=finsum_nonneg
alias l6:=tendsto_natCast_atTop_atTop
alias ᾄ:=pow_ne_zero
alias ἀ:=div_pow
alias Ί:=dist_zero_right
alias ma:=continuous_iff_continuousAt
alias mg:=riemannZeta_eq_inv_sub_mul
alias 𝔱:=div_div_eq_mul_div
alias ῧ:=eq_or_lt_of_le
alias Ἅ:=div_pos
alias m3:=mem_ball_zero_iff
alias m4:=isLittleO_log_rpow_atTop
alias m5:=intervalIntegrable_iff_integrableOn_Ioc_of_le
alias ᾥ:=mul_one_div
alias Ἔ:=map_sum
alias Ά:=lt_div_iff₀
alias nb:=harmonic_le_one_add_log
alias nm:=differentiableAt_const
alias ᾂ:=isOpen_lt
alias n3:=closure_ball
alias Ἦ:=abs_mul
alias ᾠ:=sub_nonneg
alias Ὓ:=pow_succ
alias og:=zeta_eq_tsum_one_div_nat_add_one_cpow
alias ῃ:=sub_eq_zero
alias ἷ:=pow_mul
alias Ὁ:=pow_add
alias oz:=logDeriv_congr_nhds
alias o0:=analyticOrderAt_mul
alias o9:=tendsto_zero_iff_norm_tendsto_zero
alias 𝕮:=tsum_mul_left
alias pn:=integral_rpow
alias 𝔮:=hasDerivAt_id
alias pq:=dist_triangle
alias 𝕸:=continuous_id
alias p7:=riemannZeta_ne_zero_of_one_lt_re
alias ᾧ:=neg_div
alias qa:=mul_div_cancel₀
alias ὶ:=map_mul
alias qc:=div_mul_cancel₀
alias qj:=LSeries_one_mul_Lseries_moebius
alias qm:=one_le_mul_of_one_le_of_one_le
alias qs:=norm_sub_norm_le
alias qt:=measurable_const
alias qy:=hasDerivAt_ofReal_cpow_const
alias 𝕹:=zero_lt_one
alias q8:=slope_def_field
alias q9:=pow_sum_div_card_le_sum_pow
alias ra:=norm_prod
alias 𝔬:=mul_eq_zero
alias rd:=integrableOn_Ioi_rpow_of_lt
alias rn:=LSeries_one_eq_riemannZeta
alias ro:=sub_eq_add_neg
alias rp:=mul_div_assoc'
alias 𝕲:=neg_abs_le
alias 𝔣:=div_eq_iff
alias se:=riemannZeta_one_ne_zero
alias ᾞ:=one_pow
alias 𝕶:=neg_zero
alias sh:=mul_lt_mul_of_pos_right
alias Ῐ:=lt_or_ge
alias sj:=logDeriv_prod
alias sm:=le_of_forall_pos_le_add
alias sn:=integral_complex_ofReal
alias 𝖇:=div_neg
alias su:=div_le_div₀
alias s3:=tendsto_rpow_neg_atTop
alias s4:=convex_halfSpace_re_gt
alias s5:=analyticOn_riemannZeta
alias tf:=logDeriv_mul
alias tg:=logDeriv_div
alias th:=finsum_mem_coe_finset
alias ti:=dslope_of_ne
alias ub:=tendsto_nhds_unique
alias uc:=one_div_pos
alias Ᾱ:=mul_add
alias ῥ:=abs_pos
open ArithmeticFunction renaming vonMangoldt_nonneg → ò
open Chebyshev renaming psi → Ö
open Complex renaming ofReal_re → ð,norm_natCast_cpow_of_pos → ó,ofReal_im → ā,continuousAt_ofReal_cpow_const → Ĕ,mem_reProdIm → ė,norm_cpow_eq_rpow_re_of_pos → ě,norm_ofNat → ţ,ofReal_cos → Ť,ofReal_sin → ť
open Complex.HadamardThreeLines renaming verticalClosedStrip → ß
open Filter renaming Eventually.of_forall → Û,atTop → Ć,Tendsto → ď,eventually_ge_atTop → Ę
open Finset renaming range → Ó,mem_sdiff → Ν
open MeasureTheory renaming Integrable → Þ,integral_const_mul → ù,integral_nonneg → ă,volume → Ė
open Metric renaming closedBall → Ò,mem_closedBall → á,closedBall_subset_closedBall → í,ball_subset_closedBall → Đ,mem_closedBall_self → ę
open Nat renaming le_floor_iff → ϶
open Real renaming log_two_lt_d9 → Μ,log_lt_log → ϵ,pi_lt_d2 → ἔ
open Set renaming uIcc_of_le → Ā
open _root_ renaming riemannZeta → Î,analyticOrderNatAt → Ï,riemannZeta₁ → Ð,logDeriv → Ô,analyticOrderAt → Õ,starRingEnd → Ø,isCompact_closedBall → Ü,DifferentiableOn → à,Continuous → â,if_neg → ã,Summable → ä,Differentiable → ç,ContinuousOn → è,sq_abs → é,mul_zero → ê,DifferentiableAt → ë,le_rfl → ì,if_pos → ô,AnalyticOnNhd → õ,abs_le → ö,IntervalIntegrable → ø,circleMap → ü,LSeries → ý,zero_mul → þ,HasDerivAt → ÿ,norm_one → Č,harmonic → č,norm_neg → Τ,ne_of_gt → Υ,abs_lt → Ϙ,abs_two → ἆ
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt → Ą

section
namespace É
open Complex Finset
open scoped Real
noncomputable def æ (x:ℝ):ℂ:=ϙ (((2*π*x:ℝ):ℂ)*I)
lemma Η (x:ℝ):‖æ x‖=1:=k9 _
lemma Ř (x y:ℝ):æ (x+y)=æ x*æ y:=by
 unfold æ; rw[ ←  ῐ]; congr 1; push_cast; ring
lemma Ὂ (k:ℤ):æ k=1:=by
 unfold æ
 have:(((2*π*(k:ℝ):ℝ):ℂ)*I)=(k:ℂ)*(2*π*I):=by push_cast; ring
 rw[this,Complex.exp_int_mul_two_pi_mul_I]
lemma ahq (x:ℝ) (k:ℤ):æ (x+k)=æ x:=by
 rw[Ř,Ὂ,ĝ]
lemma Θ (x:ℝ):æ (-x)=(Ø ℂ) (æ x):=by
 unfold æ
 rw[ ←  m2,ὶ,lr,n1]
 congr 1; push_cast; ring
lemma az7 (d:ℝ):æ d=(Ő (2*π*d):ℂ)+(ľ (2*π*d):ℂ)*I:=by
 unfold æ; rw[Complex.exp_mul_I, ←  Ť, ←  ť]
lemma ᾎ {x y:ℝ} (d:0<x) (q:x ≤ y) (j:y<π):
  Ő y/ľ y ≤ Ő x/ľ x:=by
 have k:0<ľ x:=Ὰ d (by linarith)
 have c:0<ľ y:=Ὰ (by linarith) j
 rw[ħ c k]
 have h:=Real.sin_nonneg_of_nonneg_of_le_pi (ᾠ.mpr q) (by linarith)
 rw[Real.sin_sub] at h
 linarith
lemma an2 {x:ℝ} (j:0<x) (d:x ≤ π/2):0 ≤ Ő x/ľ x:=
 Ū (Real.cos_nonneg_of_mem_Icc ⟨by linarith,d⟩)
  (Ὰ j (by linarith[Ŗ])).le
lemma an3 {x:ℝ} (g:0<x) (j:x ≤ π/2):Ő x/ľ x ≤ 1/x:=by
 have u:0<ľ x:=Ὰ g (by linarith[Ŗ])
 rw[ħ u g]
 rcases ῧ j with h | h
 ·rw[h,Real.cos_pi_div_two]; simp[Real.sin_pi_div_two]
 ·have k:0<Ő x:=Real.cos_pos_of_mem_Ioo ⟨by linarith,h⟩
  have:=Real.lt_tan g h
  rw[Real.tan_eq_sin_div_cos,Ά k] at this
  linarith
lemma ahr {d:ℝ} (x:ľ (π*d)≠0):
  ((-1/2:ℂ)+((-(Ő (π*d)/ľ (π*d))/2:ℝ):ℂ)*I)*(æ d-1)=1:=by
 rw[az7]
 have k:2*π*d=2*(π*d):=by ring
 rw[k,Real.cos_two_mul,Real.sin_two_mul]
 set s:=ľ (π*d)
 set c:=Ő (π*d)
 have j:s^2+c^2=1:=Real.sin_sq_add_cos_sq _
 apply Ὥ
 ·simp only[mul_re,add_re,sub_re,ð,I_re,mul_im,ā,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  ring
 ·simp only[mul_re,add_re,sub_re,ð,I_re,mul_im,ā,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  linear_combination (-2*c:ℝ)*j
lemma apx (κ:ℕ → ℝ) (z:ℕ → ℂ) (ñ:∀ j,‖z j‖=1) (K:ℕ)
  (k:∀ j,j+1<K+1 → κ j ≤ κ (j+1)):
  ‖∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+(κ 0:ℂ)*z 0‖
    ≤  κ K-κ 0:=by
 induction K with
 | zero=>
  rw[Α,norm_le_zero_iff,Finset.sum_range_one]; ring
 | succ K ih=>
  have q:=ih (λ j A ↦ k j (by omega))
  have B:=k K (by omega)
  rw[ἱ]
  have e:∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)+
    (κ (K+1):ℂ)*(z (K+1+1)-z (K+1))-(κ (K+1):ℂ)*z (K+1+1)+
    (κ 0:ℂ)*z 0=
    (∑ j∈Ó (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+
     (κ 0:ℂ)*z 0)+((κ K-κ (K+1):ℝ):ℂ)*z (K+1):=by
   push_cast; ring
  rw[e]
  refine (Ś _ _).trans ?_
  rw[ĉ,ñ,ĝ,Ĺ,Ě,abs_of_nonpos (by linarith)]
  linarith
lemma adx (φ:ℕ → ℝ) (K:ℕ) {δ:ℝ} (X:0<δ) (zn:δ ≤ 1/2)
  (hd:∀ j<K,δ ≤ φ (j+1)-φ j∧φ (j+1)-φ j ≤ 1-δ)
  (V:∀ j,j+1<K → φ (j+1)-φ j ≤ φ (j+2)-φ (j+1)):
  ‖∑ j∈Ó (K+1),æ (φ j)‖ ≤ 1+2*(Ő (π*δ)/ľ (π*δ)):=by
 have G:0<π*δ:=Ŭ Ŗ X
 have N:π*δ ≤ π/2:=by nlinarith[Ŗ]
 have Y:=an2 G N
 rcases ό K with rfl | hK
 ·simp[Η]; linarith
 set d:ℕ → ℝ:=λ j ↦ φ (j+1)-φ j with L
 set B:ℝ:=Ő (π*δ)/ľ (π*δ)
 set κ:ℕ → ℝ:=λ j ↦ -(Ő (π*d j)/ľ (π*d j))/2 with hκ
 set z:ℕ → ℂ:=λ j ↦ æ (φ j) with H
 have E:∀ j,‖z j‖=1:=λ j ↦ Η _
 have D:∀ j<K,π*δ ≤ π*d j∧π*d j ≤ π-π*δ:=by
  intro j q
  obtain ⟨F,M⟩:=hd j q
  constructor
  ·exact î F Ŗ.le
  ·have:=î M Ŗ.le; linarith
 have S:∀ j<K,ľ (π*d j)≠0:=by
  intro j q
  obtain ⟨F,M⟩:=D j q
  exact (Ὰ (by linarith) (by linarith)).ne'
 have J:∀ j<K,-B/2 ≤ κ j∧κ j ≤ B/2:=by
  intro j q
  obtain ⟨F,M⟩:=D j q
  have u1:Ő (π*d j)/ľ (π*d j) ≤ B:=
   ᾎ G F (by linarith)
  have u2:Ő (π-π*δ)/ľ (π-π*δ) ≤ 
    Ő (π*d j)/ľ (π*d j):=
   ᾎ (by linarith) M (by linarith)
  rw[Real.cos_pi_sub,Real.sin_pi_sub,ᾧ] at u2
  simp only[hκ]
  constructor <;> linarith
 have O:∀ j,j+1<K → κ j ≤ κ (j+1):=by
  intro j q
  obtain ⟨F,_⟩:=D j (by omega)
  obtain ⟨_,W⟩:=D (j+1) q
  have hm:=V j q
  have:Ő (π*d (j+1))/ľ (π*d (j+1)) ≤ 
    Ő (π*d j)/ľ (π*d j):=
   ᾎ (by linarith) (î (by simpa [L] using hm)
    Ŗ.le) (by linarith)
  simp only[hκ]; linarith
 have Q:∀ j<K,z j=((-1/2:ℂ)+(κ j:ℂ)*I)*(z (j+1)-z j):=by
  intro j q
  have U:z (j+1)=z j*æ (d j):=by
   simp only[H,L]; rw[ ←  Ř]; congr 1; ring
  rw[U,show z j*æ (d j)-z j=z j*(æ (d j)-1) by ring,mul_left_comm,
   ahr (S j q),ĝ]
 obtain ⟨k,rfl⟩:∃ k,K=k+1:=⟨K-1,by omega⟩
 have hA:∑ j∈Ó (k+1),(-1/2:ℂ)*(z (j+1)-z j)=
   (-1/2:ℂ)*(z (k+1)-z 0):=by
  rw[ ←  Ħ,r6 (λ j ↦ z j)]
 have P:∑ j∈Ó (k+1),z j=(-1/2:ℂ)*(z (k+1)-z 0)+
   I*∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[û rfl (λ j q ↦ Q j (ŏ.mp q)), ←  hA,Ħ,
    ←  ἁ]
  exact û rfl (λ j _ ↦ by ring)
 have C:∑ j∈Ó (k+1+1),z j=
   z (k+1)+(-1/2:ℂ)*(z (k+1)-z 0)+
    I*∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[ἱ,P]; ring
 have Z:=apx κ z E k (λ j q ↦ O j q)
 set T:=∑ j∈Ó (k+1),(κ j:ℂ)*(z (j+1)-z j)
 have hT:‖T‖ ≤ (κ k-κ 0)+|κ k|+|κ 0|:=by
  have e:T=(T-(κ k:ℂ)*z (k+1)+(κ 0:ℂ)*z 0)+(κ k:ℂ)*z (k+1)-
    (κ 0:ℂ)*z 0:=by ring
  rw[e]
  refine (Ũ _ _).trans ?_
  refine (Ŝ (Ś _ _) ì).trans ?_
  rw[ĉ,ĉ,E,E,ĝ,ĝ,Ĺ,Ĺ,
   Ě,Ě]
  linarith
 rw[H] at C
 simp only at C
 rw[C]
 have e2:æ (φ (k+1))+(-1/2:ℂ)*(æ (φ (k+1))-æ (φ 0))=
   (1/2:ℂ)*æ (φ (k+1))+(1/2:ℂ)*æ (φ 0):=by ring
 rw[e2]
 refine (Ś _ _).trans ?_
 refine (Ŝ (Ś _ _) ì).trans ?_
 rw[ĉ,ĉ,ĉ,Η,Η,ᾱ]
 have F:‖(1/2:ℂ)‖=1/2:=by norm_num
 rw[F]
 obtain ⟨a1,a2⟩:=J k (by omega)
 obtain ⟨b1,b2⟩:=J 0 (by omega)
 have:(κ k-κ 0)+|κ k|+|κ 0| ≤ 2*B:=by
  rcases abs_cases (κ k) with ⟨h,_⟩ | ⟨h,_⟩ <;>
  rcases abs_cases (κ 0) with ⟨h',_⟩ | ⟨h',_⟩ <;> linarith
 linarith
lemma arp {δ:ℝ} (k:0<δ) (x:δ ≤ 1/2):
  1+2*(Ő (π*δ)/ľ (π*δ)) ≤ 2/δ:=by
 have c:0<π*δ:=Ŭ Ŗ k
 have j:π*δ ≤ π/2:=by nlinarith[Ŗ]
 have h:=an3 c j
 have q:3<π:=ᾝ
 have w:1/(π*δ) ≤ 1/(3*δ):=Ἴ (by positivity) (by nlinarith)
 have B:2/δ-(1+2*(1/(3*δ)))=(4/3-δ)/δ:=by field_simp; ring
 have A:0 ≤ (4/3-δ)/δ:=Ū (by linarith) k.le
 linarith
lemma 𝓿 (φ:ℕ → ℝ) {A B:ℕ} (J:A ≤ B) {δ:ℝ} (F:0<δ) (E:δ ≤ 1/2)
  (k:ℤ) (K:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (H:∀ n,A ≤ n → n+1<B → φ (n+1)-φ n ≤ φ (n+2)-φ (n+1)):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 2/δ:=by
 set ψ:ℕ → ℝ:=λ j ↦ φ (A+j)-k*(A+j:ℕ)
 have D:=adx ψ (B-A) F E
  (by
   intro j G
   obtain ⟨O,N⟩:=K (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have e:A+(j+1)=A+j+1:=by ring
   rw[e]; constructor <;> linarith)
  (by
   intro j G
   have h:=H (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have L:A+(j+1)=A+j+1:=by ring
   have M:A+(j+2)=A+j+2:=by ring
   rw[L,M]; linarith)
 have C:∑ n∈Icc A B,æ (φ n)=∑ j∈Ó (B-A+1),æ (ψ j):=by
  rw[ ←  Ὡ,ᾅ]
  rw[show B+1-A=B-A+1 by omega]
  refine û rfl (λ j _ ↦ ?_)
  simp only[ψ]
  rw[ro,show (-( (k:ℝ)*((A+j:ℕ):ℝ)))=(((-(k*(A+j:ℕ)):ℤ)):ℝ) by
   push_cast; ring,ahq]
 rw[C]
 exact D.trans (arp F E)
lemma ady (φ:ℕ → ℝ) {A B:ℕ} (j:A ≤ B) {δ:ℝ} (G:0<δ)
  (F:δ ≤ 1/2) (k:ℤ)
  (E:∀ n,A ≤ n → n<B → k+δ ≤ φ (n+1)-φ n∧φ (n+1)-φ n ≤ k+1-δ)
  (D:∀ n,A ≤ n → n+1<B → φ (n+2)-φ (n+1) ≤ φ (n+1)-φ n):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 2/δ:=by
 have g:=𝓿 (λ n ↦ -φ n) j G F (-k-1)
  (by
   intro n C q
   obtain ⟨a,b⟩:=E n C q
   push_cast; constructor <;> linarith)
  (by intro n C q; have:=D n C q; linarith)
 have e:∑ n∈Icc A B,æ (-φ n)=(Ø ℂ) (∑ n∈Icc A B,æ (φ n)):=by
  rw[Ἔ]; exact û rfl (λ n _ ↦ Θ _)
 rw[e,Ἂ] at g
 exact g
def Ă (φ:ℕ → ℝ) (n:ℕ):ℝ:=φ (n+1)-φ n
lemma ᾏ (φ:ℕ → ℝ) {A B:ℕ} {f:ℝ}
  (q:∀ n,A ≤ n → n+2 ≤ B → f ≤ Ă φ (n+1)-Ă φ n):
  ∀ j n,A ≤ n → n+j+1 ≤ B → (j:ℝ)*f ≤ Ă φ (n+j)-Ă φ n:=by
 intro j
 induction j with
 | zero=>intro n _ _; simp
 | succ j ih=>
  intro n k x
  have C:=ih n k (by omega)
  have D:=q (n+j) (by omega) (by omega)
  rw[show n+(j+1)=n+j+1 by ring]
  push_cast; linarith
lemma zo (G:Finset ℕ) (f:G.Nonempty)
  (g:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G):
  G=Icc (G.min' f) (G.max' f):=by
 ext n
 constructor
 ·intro d
  exact ē.mpr ⟨G.min'_le n d,G.le_max' n d⟩
 ·intro d
  rw[ē] at d
  exact g _ (G.min'_mem f) _ (G.max'_mem f) n d.1 d.2
lemma 𝓤 (s:Finset ℕ) (φ:ℕ → ℝ):‖∑ n∈s,æ (φ n)‖ ≤ s.card:=by
 refine (ŀ _ _).trans ?_
 simp[Η]
lemma aeo (G:Finset ℕ) (c:ℝ) (E:0 ≤ c)
  (h:∀ a∈G,∀ b∈G,a ≤ b → (b:ℝ)-a ≤ c):(G.card:ℝ) ≤ c+1:=by
 rcases G.eq_empty_or_nonempty with B | f
 ·rw[B]; simp; linarith
 have k:G.min' f ≤ G.max' f:=G.min'_le _ (G.max'_mem f)
 have C:G ⊆ Icc (G.min' f) (G.max' f):=λ n z ↦ 
  ē.mpr ⟨G.min'_le n z,G.le_max' n z⟩
 have A:=Ž C
 rw[Ὤ] at A
 have H:=h _ (G.min'_mem f) _ (G.max'_mem f) k
 have J:((G.max' f+1-G.min' f:ℕ):ℝ)=(G.max' f:ℝ)-G.min' f+1:=by
  rw[ὁ (by omega)]; push_cast; ring
 have D:(G.card:ℝ) ≤ ((G.max' f+1-G.min' f:ℕ):ℝ):=by exact_mod_cast A
 linarith
lemma 𝓘             (φ : ℕ → ℝ) {A B : ℕ} (hAB : A + 1 ≤ B) {lam δ : ℝ} (vu   : 0 < lam)
    (uf : 0 < δ) (zn  : δ ≤ 1 / 2)
    (Z : ∀ n, A ≤ n → n + 2 ≤ B → lam ≤ Ă φ (n + 1) - Ă φ n) :
    ‖∑ n ∈ Icc A B, æ (φ n)‖ ≤
      1 + (Ă φ (B - 1) - Ă φ A + 2) * (2 * δ / lam + 1 + 2 / δ) := by
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have R := ᾏ    φ Z
  have D : ∀ n m, A ≤ n → n ≤ m → m ≤ j → Ă φ n ≤ Ă φ m := by
    intro n m C O hm
    have := R (m - n) n C (by omega)
    rw [show n + (m - n) = m by omega] at this
    have : (0 : ℝ) ≤ ((m - n : ℕ) : ℝ) * lam := by positivity
    linarith
  set κ : ℕ → ℤ := λ n ↦  ⌊Ă φ n + δ⌋ with hκ
  have E   : ∀ n m, A ≤ n → n ≤ m → m ≤ j → κ n ≤ κ m := by
    intro n m C O hm
    exact Int.floor_le_floor (by linarith [D n m C O hm])
  have H : ∀ n, (κ n : ℝ) ≤ Ă φ n + δ ∧ Ă φ n + δ < κ n + 1 := λ n ↦ 
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [Finset.sum_Icc_succ_top (by omega), ← Finset.sum_fiberwise_of_maps_to
    (g := κ) (t := Icc (κ A) (κ j)) (by
      intro n C
      rw [Finset.mem_Icc] at C ⊢
      exact ⟨E   A n ì C.1 C.2, E   n j C.1 C.2 ì⟩)]
  set W : ℝ := 2 * δ / lam + 1 + 2 / δ
  have yu   : ∀ k : ℤ, ‖∑ n ∈ Icc A j with κ n = k, æ (φ n)‖ ≤ W := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not _ (λ n ↦  Ă φ n < k + δ)]
    refine (norm_add_le _ _).trans ?_
    rw [Finset.filter_filter, Finset.filter_filter]
    set Y := (Icc A j).filter (λ n ↦  κ n = k ∧ Ă φ n < k + δ)
    set Gg := (Icc A j).filter (λ n ↦  κ n = k ∧ ¬ Ă φ n < k + δ)
    have U : ‖∑ n ∈ Y, æ (φ n)‖ ≤ 2 * δ / lam + 1 := by
      refine (𝓤                  _ _).trans ?_
      refine aeo               Y (2 * δ / lam) (by positivity) ?_
      intro a K b Q X
      simp only [Y, Finset.mem_filter, Finset.mem_Icc] at K Q
      have hg := R (b - a) a K.1.1 (by omega)
      rw [show a + (b - a) = b by omega, Nat.cast_sub X] at hg
      have x1  := (H a).1
      rw [K.2.1] at x1 
      have hk2 := Q.2.2
      rw [le_div_iff₀ vu  ]; linarith
    have hg : ‖∑ n ∈ Gg, æ (φ n)‖ ≤ 2 / δ := by
      rcases Gg.eq_empty_or_nonempty with he | J 
      · rw [he]; simp; positivity
      have y7    : ∀ a ∈ Gg, ∀ b ∈ Gg, ∀ m, a ≤ m → m ≤ b → m ∈ Gg := by
        intro a K b U m M V
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at K U ⊢
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · have := E   a m K.1.1 M (by omega)
          have := E   m b (by omega) V U.1.2
          omega
        · have := D a m K.1.1 M (by omega)
          intro v7 ; exact K.2.2 (by linarith)
      rw [zo            Gg J  y7   ]
      have S : Gg.min' J  ≤ Gg.max' J  := Gg.min'_le _ (Gg.max'_mem J )
      have T   : ∀ n, Gg.min' J  ≤ n → n ≤ Gg.max' J  → n ∈ Gg := λ n P Z ↦ 
        y7    _ (Gg.min'_mem J ) _ (Gg.max'_mem J ) n P Z
      refine 𝓿           φ S uf zn  k ?_ ?_
      · intro n P L
        have C := T   n P L.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at C
        have := H n
        rw [C.2.1] at this
        change k + δ ≤ Ă φ n ∧ Ă φ n ≤ k + 1 - δ
        constructor
        · push Not at C; exact C.2.2
        · linarith [this.2]
      · intro n P L
        have C := T   (n + 1) (by omega) L.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at C
        have := D n (n + 1) (by have := (T   n P (by omega)); simp only [Gg,
          Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1) (by omega) C.1.2
        simpa [Ă] using this
    linarith
  have a8l    : (((Icc (κ A) (κ j)).card : ℕ) : ℝ) ≤ Ă φ j - Ă φ A + 2 := by
    rw [Int.card_Icc]
    have hle : κ A ≤ κ j := E   A j ì (by omega) ì
    have h0 : (0 : ℤ) ≤ κ j + 1 - κ A := by omega
    have : (((κ j + 1 - κ A).toNat : ℕ) : ℝ) = ((κ j + 1 - κ A : ℤ) : ℝ) := by
      have := congrArg (λ z : ℤ ↦  (z : ℝ)) (Int.toNat_of_nonneg h0)
      exact_mod_cast this
    rw [this]; push_cast
    have a1 := (H A).2
    have a2 := (H j).1
    linarith
  have hW : 0 ≤ W := by positivity
  calc ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, æ (φ n) + æ (φ (j + 1))‖
      ≤ ‖∑ k ∈ Icc (κ A) (κ j), ∑ n ∈ Icc A j with κ n = k, æ (φ n)‖ + 1 := by
        refine (norm_add_le _ _).trans ?_; rw [Η     ]
    _ ≤ (∑ k ∈ Icc (κ A) (κ j), W) + 1 := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (λ k _ ↦  yu   k))
    _ = ((Icc (κ A) (κ j)).card : ℝ) * W + 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Ă φ j - Ă φ A + 2) * W + 1 := by gcongr
    _ = _ := by ring
lemma afg (φ:ℕ → ℝ) {A B:ℕ} (G:A+1 ≤ B) {C:ℝ} (E:0<C)
  (L:∀ n,A ≤ n → n+2 ≤ B → C ≤ Ă φ (n+1)-Ă φ n):
  ‖∑ n∈Icc A B,æ (φ n)‖ ≤ (Ă φ (B-1)-Ă φ A+2)*(6+4/å C):=by
 have U:0 ≤ Ă φ (B-1)-Ă φ A:=by
  have:=ᾏ φ L (B-1-A) A ì (by omega)
  rw[show A+(B-1-A)=B-1 by omega] at this
  have:(0:ℝ) ≤ ((B-1-A:ℕ):ℝ)*C:=by positivity
  linarith
 have F:0<å C:=ὀ.mpr E
 have S:å C^2=C:=ᾲ E.le
 have J:∃ δ:ℝ,0<δ∧δ ≤ 1/2∧2*δ/C+1+2/δ ≤ 5+4/å C:=by
  by_cases K:C ≤ 1/4
  ·refine ⟨å C,F, ?_, ?_⟩
   ·rw[show (1/2:ℝ)=å (1/4) by
     rw[show (1/4:ℝ)=(1/2)^2 by norm_num,ϰ (by norm_num)]]
    exact ϝ K
   ·have Q:=ὧ E.le
    have:2*å C/C=2/å C:=by
     rw[div_eq_div_iff E.ne' F.ne']; linear_combination 2*Q
    rw[this]
    have:4/å C=2/å C+2/å C:=by ring
    linarith
  ·push Not at K
   refine ⟨1/2,by norm_num,ì, ?_⟩
   have R:1/å C ≤ 4:=by
    rw[ĕ F]
    have:(1/4:ℝ) ≤ å C:=by
     rw[show (1/4:ℝ)=å (1/16) by
      rw[show (1/16:ℝ)=(1/4)^2 by norm_num,ϰ (by norm_num)]]
     exact ϝ (by linarith)
    linarith
   have H:2*(1/2)/C=(1/å C)*(1/å C):=by
    rw[div_mul_div_comm,Œ,ὧ E.le]; ring
   rw[H]
   have:(1/å C)*(1/å C) ≤ 4*(1/å C):=
    ą R (by positivity)
   have e:4/å C=4*(1/å C):=by ring
   have O:2/(1/2:ℝ)=4:=by norm_num
   rw[e,O]; linarith
 obtain ⟨δ,P,M,T⟩:=J
 have:=𝓘 φ G E P M L
 have V:0 ≤ 4/å C:=by positivity
 calc ‖∑ n∈Icc A B,æ (φ n)‖ ≤ 1+(Ă φ (B-1)-Ă φ A+2)*(2*δ/C+1+2/δ):=
       this
  _ ≤ 1+(Ă φ (B-1)-Ă φ A+2)*(5+4/å C):=by gcongr
  _ ≤ _:=by nlinarith
lemma yx (f:ℕ → ℂ) {A B H r:ℕ} (q:H ≤ A) (v:r<H)
  (k:∀ n,(n<A∨B<n) → f n=0):
  ∑ m∈Icc (A+1-H) B,f (m+r)=∑ n∈Icc A B,f n:=by
 rw[ ←  Ὡ, ←  Ὡ,Finset.sum_Ico_add']
 symm
 apply Finset.sum_subset
 ·intro n j
  simp only[Ἳ] at j ⊢
  omega
 ·intro n _ j
  apply k
  simp only[Ἳ] at j
  omega
lemma arq (z:ℕ → ℂ) {A B H:ℕ} (j:H ≤ A)
  (F:∀ n,(n<A∨B<n) → z n=0):
  (H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2 ≤ ((B+H-A:ℕ):ℝ)*
   ∑ r∈Ó H,∑ r'∈Ó H,
    ‖∑ m∈Icc (A+1-H) B,z (m+r)*(Ø ℂ) (z (m+r'))‖:=by
 set M:=Icc (A+1-H) B
 set v:ℕ → ℂ:=λ m ↦ ∑ r∈Ó H,z (m+r)
 have E:M.card=B+1-(A+1-H):=by simp only[M,Ὤ]
 have J:(H:ℂ)*∑ n∈Icc A B,z n=∑ m∈M,v m:=by
  simp only[v]
  rw[ϱ]
  rw[û rfl (λ r k ↦ yx z j (ŏ.mp k) F)]
  rw[ķ,Ἥ,Ł]
 have G:‖∑ m∈M,v m‖^2 ≤ (M.card:ℝ)*∑ m∈M,‖v m‖^2:=by
  calc ‖∑ m∈M,v m‖^2 ≤ (∑ m∈M,‖v m‖)^2:=by
        gcongr; exact ŀ _ _
   _ ≤ _:=sq_sum_le_card_mul_sum_sq
 have K:∀ m,(‖v m‖^2:ℝ)=(∑ r∈Ó H,∑ r'∈Ó H,
   z (m+r)*(Ø ℂ) (z (m+r'))).re:=by
  intro m
  have:v m*(Ø ℂ) (v m)=∑ r∈Ó H,∑ r'∈Ó H,
    z (m+r)*(Ø ℂ) (z (m+r')):=by
   simp only[v]; rw[Ἔ,ὕ]
  rw[ ←  this,ῦ]
  norm_cast
 have L:∑ m∈M,‖v m‖^2 ≤ ∑ r∈Ó H,∑ r'∈Ó H,
   ‖∑ m∈M,z (m+r)*(Ø ℂ) (z (m+r'))‖:=by
  simp_rw[K]
  rw[ ←  Complex.re_sum]
  rw[ϱ]
  simp_rw[ϱ (s:=M)]
  refine (ot _).trans ?_
  exact (ŀ _ _).trans (đ (λ r _ ↦ ŀ _ _))
 have e:(H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2=‖∑ m∈M,v m‖^2:=by
  rw[ ←  J,ĉ,ŝ,ὴ]
 have D:M.card ≤ B+H-A:=by rw[E]; omega
 rw[e]
 refine G.trans ?_
 have N:0 ≤ ∑ m∈M,‖v m‖^2:=ŧ (λ _ _ ↦ by positivity)
 calc (M.card:ℝ)*∑ m∈M,‖v m‖^2 ≤ ((B+H-A:ℕ):ℝ)*∑ m∈M,‖v m‖^2:=by
       gcongr
  _ ≤ _:=by gcongr
def Ὦ (φ:ℕ → ℝ) (n:ℕ):ℝ:=Ă φ (n+1)-Ă φ n
def ἐ (φ:ℕ → ℝ) (n:ℕ):ℝ:=Ὦ φ (n+1)-Ὦ φ n
lemma auo (u:ℕ → ℝ) {A:ℕ} {c:ℝ}:
  ∀ j,(∀ n,A ≤ n → n<A+j → u (n+1)-u n ≤ c) → u (A+j)-u A ≤ j*c:=by
 intro j
 induction j with
 | zero=>intro _; simp
 | succ j ih=>
  intro h
  have f:=ih (λ n f k ↦ h n f (by omega))
  have k:=h (A+j) (by omega) (by omega)
  rw[show A+(j+1)=A+j+1 by ring]
  push_cast; linarith
lemma ῶ (φ:ℕ → ℝ) (h m:ℕ):
  Ă (λ m ↦ φ (m+h)-φ m) m=∑ j∈Ó h,Ὦ φ (m+j):=by
 have:=r6 (λ j ↦ Ă φ (m+j)) h
 have e:∑ j∈Ó h,Ὦ φ (m+j)=∑ j∈Ó h,(Ă φ (m+(j+1))-Ă φ (m+j)):=by
  refine û rfl (λ j _ ↦ ?_)
  simp only[Ὦ]; rw[show m+(j+1)=m+j+1 by ring]
 rw[e,this]
 simp only[Ă]
 rw[show m+1+h=m+h+1 by ring]
 simp only[ŵ]
 ring
lemma 𝓠 (φ:ℕ → ℝ) (h n:ℕ):
  Ă (λ m ↦ φ (m+h)-φ m) (n+1)-Ă (λ m ↦ φ (m+h)-φ m) n=
   ∑ j∈Ó h,ἐ φ (n+j):=by
 rw[ῶ,ῶ, ←  Ἡ]
 refine û rfl (λ j _ ↦ ?_)
 simp only[ἐ]
 rw[show n+1+j=n+j+1 by ring]
lemma agg (φ:ℕ → ℝ) {A B:ℕ} (hAB:A ≤ B) {ν κ:ℝ} (hν:0<ν)
  (ars:ν^2 ≤ 1/2) (hκ:1 ≤ κ) (hA:2/ν ≤ A)
  (h3:∀ n,A ≤ n → n+3 ≤ B → ν^4 ≤ ἐ φ n∧ἐ φ n ≤ κ*ν^4):
  ‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ 
   22*κ*((B-A+1:ℕ):ℝ)^2*ν+22*((B-A+1:ℕ):ℝ)/ν^2:=by
 set N:ℕ:=B-A+1 with hN
 have bd0:ν ≤ 1:=by nlinarith
 have az8:1 ≤ 1/ν:=by rw[Ĥ hν]; linarith
 have bck:1 ≤ 1/ν^2:=by rw[Ĥ (by positivity)]; nlinarith
 have hN1:(1:ℝ) ≤ N:=by exact_mod_cast (show 1 ≤ N by omega)
 have agh:((Icc A B).card:ℝ)=N:=by
  rw[Ὤ,hN,show B+1-A=B-A+1 by omega]
 have hS:‖∑ n∈Icc A B,æ (φ n)‖ ≤ N:=by
  rw[ ←  agh]; exact 𝓤 _ _
 set H:ℕ:=⌈1/ν⌉₊ with hH
 have U:1/ν ≤ H:=Ϡ _
 have V:(H:ℝ) ≤ 2/ν:=by
  have:=ἳ (show 0 ≤ 1/ν by positivity)
  have:(2:ℝ)/ν=1/ν+1/ν:=by ring
  linarith
 have bcl:(1:ℝ) ≤ H:=az8.trans U
 have L:H ≤ A:=by exact_mod_cast V.trans hA
 by_cases Y:N<H
 ·
  have h1:(N:ℝ)<1/ν:=Nat.lt_ceil.mp Y
  have h2:1/ν ≤ 1/ν^2:=by
   rw[ħ hν (by positivity)]; nlinarith
  have hp:0 ≤ 22*κ*(N:ℝ)^2*ν:=by positivity
  have h3':(N:ℝ)*(1/ν^2) ≤ 22*N/ν^2:=by
   rw[ᾥ]; gcongr; linarith
  have hS2:‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ (N:ℝ)*(N:ℝ):=by
   rw[sq]; exact Ď hS hS (ċ _) (by positivity)
  have h4:(N:ℝ)*(N:ℝ) ≤ (N:ℝ)*(1/ν^2):=
   î (by linarith) (by positivity)
  linarith
 push Not at Y
 set J:ℝ:=10*N*κ*ν+11/ν^2 with M
 have bd1:0 ≤ J:=by positivity
 set z:ℕ → ℂ:=λ n ↦ if A ≤ n∧n ≤ B then æ (φ n) else 0 with ñ
 have xh:∀ n,(n<A∨B<n) → z n=0:=by
  intro n G; simp only[ñ]; rw[ã (by omega)]
 have hS':∑ n∈Icc A B,æ (φ n)=∑ n∈Icc A B,z n:=by
  refine û rfl (λ n G ↦ ?_)
  rw[ē] at G; simp only[ñ]; rw[ô G]
 set C:ℕ → ℕ → ℂ:=λ r E ↦ 
  ∑ m∈Icc (A+1-H) B,z (m+r)*(Ø ℂ) (z (m+E)) with hC
 have ate:∀ r E,E<r → r<H → 
   C r E=∑ n∈Icc A (B-(r-E)),æ (φ (n+(r-E))-φ n):=by
  intro r E hrr K
  set h:=r-E
  have e1:C r E=∑ m∈Icc (A+1-H) B,
    (λ n ↦ z (n+h)*(Ø ℂ) (z n)) (m+E):=by
   refine û rfl (λ m _ ↦ ?_)
   simp only
   rw[show m+E+h=m+r by omega]
  rw[e1,yx (λ n ↦ z (n+h)*(Ø ℂ) (z n)) L (by omega)
   (λ n G ↦ by simp only[xh n G,map_zero,ê])]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  ·intro n G; simp only[ē] at G ⊢; omega
  ·intro n G
   simp only[Ν,ē] at G
   rw[xh (n+h) (by omega),þ]
  ·intro n G
   simp only[ē] at G
   simp only[ñ]
   rw[ô (by omega),ô (by omega), ←  Θ, ←  Ř]
   ring_nf
 have az9:∀ r E,C r E=(Ø ℂ) (C E r):=by
  intro r E
  simp only[hC,Ἔ,ὶ,Complex.conj_conj]
  exact û rfl (λ m _ ↦ Ŵ _ _)
 have a0a:∀ r,r<H → ‖C r r‖ ≤ N:=by
  intro r K
  have:C r r=∑ n∈Icc A B,(λ n ↦ z n*(Ø ℂ) (z n)) n:=by
   rw[ ←  yx (λ n ↦ z n*(Ø ℂ) (z n)) L K
    (λ n G ↦ by simp only[xh n G,þ])]
  rw[this]
  refine (ŀ _ _).trans ?_
  have:∀ n∈Icc A B,‖z n*(Ø ℂ) (z n)‖ ≤ 1:=by
   intro n G
   rw[ē] at G
   simp only[ñ]; rw[ô G,ĉ,Ἂ,Η]; norm_num
  refine (đ this).trans ?_
  rw[ķ,Ł,ĝ,agh]
 have Q:∀ h,1 ≤ h → h<H → 
   ‖∑ n∈Icc A (B-h),æ (φ (n+h)-φ n)‖ ≤ J:=by
  intro h hh1 hhH
  set g:ℕ → ℝ:=λ m ↦ φ (m+h)-φ m with hg
  have bd2:1 ≤ J:=by
   have:0 ≤ 10*N*κ*ν:=by positivity
   have e:(11:ℝ)/ν^2=11*(1/ν^2):=by ring
   rw[M,e]; linarith
  by_cases P:A+1 ≤ B-h
  ·have h2:∀ n,A ≤ n → n+2 ≤ B-h → ν^4 ≤ Ă g (n+1)-Ă g n:=by
    intro n G hn2
    rw[hg,𝓠]
    have:∀ j∈Ó h,ν^4 ≤ ἐ φ (n+j):=λ j hj ↦ 
     (h3 (n+j) (by omega) (by have:=ŏ.mp hj; omega)).1
    have hs:=đ this
    rw[ķ,Ἥ,Ł] at hs
    have:(1:ℝ) ≤ h:=by exact_mod_cast hh1
    nlinarith[Ķ hν 4]
   have uf:0<ν^2:=by positivity
   have key:=𝓘 g P (Ķ hν 4) uf ars h2
   have hD:Ă g (B-h-1)-Ă g A ≤ N*(2*κ*ν^3):=by
    have ht:=auo (Ă g) (A:=A) (c:=h*(κ*ν^4)) (B-h-1-A) (by
     intro n G hn2
     rw[hg,𝓠]
     have:∀ j∈Ó h,ἐ φ (n+j) ≤ κ*ν^4:=λ j hj ↦ 
      (h3 (n+j) (by omega) (by have:=ŏ.mp hj; omega)).2
     have hs:=đ this
     rw[ķ,Ἥ,Ł] at hs
     exact hs)
    rw[show A+(B-h-1-A)=B-h-1 by omega] at ht
    have hj:((B-h-1-A:ℕ):ℝ) ≤ N:=by
     rw[hN]; exact_mod_cast (by omega)
    have bd3:(h:ℝ)*ν ≤ 2:=by
     have:(h:ℝ) ≤ H:=by exact_mod_cast hhH.le
     have:=(Ĥ hν).mp (this.trans V); linarith
    have hc:0 ≤ (h:ℝ)*(κ*ν^4):=by positivity
    calc Ă g (B-h-1)-Ă g A ≤ ((B-h-1-A:ℕ):ℝ)*(h*(κ*ν^4)):=ht
     _ ≤ N*(h*(κ*ν^4)):=by gcongr
     _=N*(κ*ν^3)*(h*ν):=by ring
     _ ≤ N*(κ*ν^3)*2:=by gcongr
     _=_:=by ring
   have hw:2*ν^2/ν^4+1+2/ν^2 ≤ 5/ν^2:=by
    have e:2*ν^2/ν^4=2/ν^2:=by field_simp
    rw[e]
    have e2:(5:ℝ)/ν^2=2/ν^2+2/ν^2+1/ν^2:=by ring
    rw[e2]; linarith
   have hD0:0 ≤ Ă g (B-h-1)-Ă g A:=by
    have:=ᾏ g h2 (B-h-1-A) A ì (by omega)
    rw[show A+(B-h-1-A)=B-h-1 by omega] at this
    have:(0:ℝ) ≤ ((B-h-1-A:ℕ):ℝ)*ν^4:=by positivity
    linarith
   have hw0:0 ≤ 2*ν^2/ν^4+1+2/ν^2:=by positivity
   calc ‖∑ n∈Icc A (B-h),æ (φ (n+h)-φ n)‖
      ≤  1+(Ă g (B-h-1)-Ă g A+2)*(2*ν^2/ν^4+1+2/ν^2):=key
    _ ≤ 1+(N*(2*κ*ν^3)+2)*(5/ν^2):=by gcongr
    _=1+10*N*κ*ν+10/ν^2:=by field_simp; ring
    _ ≤ J:=by
     rw[M]
     have e:(11:ℝ)/ν^2=10/ν^2+1/ν^2:=by ring
     rw[e]; linarith
  ·
   have hc:(Icc A (B-h)).card ≤ 1:=by rw[Ὤ]; omega
   refine (𝓤 _ _).trans ?_
   have:((Icc A (B-h)).card:ℝ) ≤ 1:=by exact_mod_cast hc
   linarith
 have hCb:∀ r,r<H → ∀ E,E<H → ‖C r E‖ ≤ (if E=r then (N:ℝ) else 0)+J:=by
  intro r K E O
  rcases lt_trichotomy E r with v7 | Z | hgt
  ·rw[ã v7.ne,ate r E v7 K,ϟ]
   exact Q (r-E) (by omega) (by omega)
  ·rw[ô Z,Z]; linarith[a0a r K]
  ·rw[ã hgt.ne',az9,Ἂ,ate E r hgt O,ϟ]
   exact Q (E-r) (by omega) (by omega)
 have a32:∀ r,r<H → ∑ E∈Ó H,‖C r E‖ ≤ N+H*J:=by
  intro r K
  refine (đ (λ E O ↦ hCb r K E (ŏ.mp O))).trans ?_
  rw[ἁ,Finset.sum_ite_eq' (Ó H) r,ô (ŏ.mpr K),
   ķ,Ἥ,Ł]
 have bd4:∑ r∈Ó H,∑ E∈Ó H,‖C r E‖ ≤ H*(N+H*J):=by
  refine (đ (λ r K ↦ a32 r (ŏ.mp K))).trans ?_
  rw[ķ,Ἥ,Ł]
 have hW:=arq z L xh
 rw[ ←  hS'] at hW
 have hBH:((B+H-A:ℕ):ℝ) ≤ 2*N:=by
  have:B+H-A ≤ 2*N:=by omega
  exact_mod_cast this
 have u5:(H:ℝ)^2*‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ (2*N)*(H*(N+H*J)):=by
  refine hW.trans ?_
  have h0:0 ≤ ∑ r∈Ó H,∑ E∈Ó H,‖C r E‖:=
   ŧ (λ _ _ ↦ ŧ (λ _ _ ↦ ċ _))
  calc ((B+H-A:ℕ):ℝ)*∑ r∈Ó H,∑ E∈Ó H,‖C r E‖
     ≤  (2*N)*∑ r∈Ó H,∑ E∈Ó H,‖C r E‖:=by gcongr
   _ ≤ _:=by gcongr
 have hHp:(0:ℝ)<H:=by linarith
 have e:(2*(N:ℝ))*(H*(N+H*J))=(H:ℝ)^2*(2*N*(N/H+J)):=by
  field_simp
 rw[e] at u5
 have hX:=lg u5 (by positivity)
 have hNH:(N:ℝ)/H ≤ N*ν:=by
  rw[ĕ hHp]
  have:=(ĕ hν).mp U
  nlinarith
 calc ‖∑ n∈Icc A B,æ (φ n)‖^2 ≤ 2*N*(N/H+J):=hX
  _ ≤ 2*N*(N*ν+J):=by gcongr
  _ = 2*(N:ℝ)^2*ν+20*κ*(N:ℝ)^2*ν+22*N/ν^2:=by
      rw[M]; field_simp; ring
  _ ≤ _:=by
      have:2*(N:ℝ)^2*ν ≤ 2*κ*(N:ℝ)^2*ν:=by
       have:0 ≤ (N:ℝ)^2*ν:=by positivity
       nlinarith
      linarith
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
noncomputable def Ŀ (s:ℂ) (n:ℕ):ℂ:=
 ∫ x in (n:ℝ)..(n+1),((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)
lemma ahs {x:ℝ} (c:0<x) (r:ℂ):(x:ℂ)^(r+1)=x*(x:ℂ)^r:=by
 rw[ᾯ _ _ (ofReal_ne_zero.mpr c.ne'),p6,Ŵ]
lemma zw (s:ℂ) {n:ℕ} (j:1 ≤ n):
  è (λ x:ℝ ↦ ((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (ἇ (n:ℝ) (n+1)):=by
 have q:(0:ℝ)<n:=by exact_mod_cast j
 intro x g
 rw[Ἷ (by linarith)] at g
 have k:0<x:=by linarith[g.1]
 apply 𝕰
 apply p4
 ·exact (continuous_ofReal.comp (𝕸.sub Χ)).continuousAt
 ·exact Ĕ x _ (Or.inr k.ne')
lemma 𝓴 {s:ℂ} (J:s≠0) (K:s≠1) {n:ℕ} (E:1 ≤ n):
  Ŀ s n=((n+1:ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s)+
   n*((n+1:ℂ)^(-s)-(n:ℂ)^(-s))/s:=by
 have N:(0:ℝ)<n:=by exact_mod_cast E
 have C:(1-s)≠0:=İ.mpr (ᾆ K)
 set F:ℝ → ℂ:=λ y ↦ (y:ℂ)^(1-s)/(1-s)+n*(y:ℂ)^(-s)/s with H
 have k:∀ x∈ἇ (n:ℝ) (n+1),ÿ F
   (((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) x:=by
  intro x G
  rw[Ἷ (by linarith)] at G
  have B:0<x:=by linarith[G.1]
  have d1:=(qy B.ne' C).div_const (1-s)
  have Ὦ:=((qy B.ne' (neg_ne_zero.mpr J)).const_mul
   (n:ℂ)).div_const s
  refine (d1.add Ὦ).congr_deriv ?_
  have L:(1-s-1:ℂ)=(-s-1)+1:=by ring
  rw[L,ahs B]
  field_simp
  push_cast
  ring
 have j:=(zw s E).intervalIntegrable (μ:=MeasureTheory.volume)
 unfold Ŀ
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt k j]
 simp only[H]
 push_cast
 field_simp
 ring
lemma ᾚ {s:ℂ} (A:0 ≤ s.re) {n:ℕ} (z:1 ≤ n):
  ‖Ŀ s n‖ ≤ (n:ℝ)^(-s.re-1):=by
 have q:(0:ℝ)<n:=by exact_mod_cast z
 have:=gs (a:=(n:ℝ)) (b:=n+1)
  (C:=(n:ℝ)^(-s.re-1))
  (f:=λ x:ℝ ↦ ((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (by
   intro x j
   rw[Set.uIoc_of_le (by linarith)] at j
   have k:0<x:=by linarith[j.1]
   rw[ĉ,Ĺ,Ě,ě k]
   have D:|x-n| ≤ 1:=by rw[ö]; constructor <;> linarith[j.1,j.2]
   have B:x^(-s-1).re ≤ (n:ℝ)^(-s.re-1):=by
    have:(-s-1).re=-s.re-1:=by simp
    rw[this]
    exact Ὗ q j.1.le (by linarith)
   calc |x-n| *x^(-s-1).re ≤ 1*(n:ℝ)^(-s.re-1):=by
         gcongr
    _=_:=Œ _)
 unfold Ŀ
 simpa using this
lemma alp {s:ℂ} (E:0<s.re) {n:ℕ} (q:1 ≤ n):
  ‖Ŀ s n‖ ≤ ((n:ℝ)^(-s.re)-((n:ℝ)+1)^(-s.re))/s.re:=by
 have F:(0:ℝ)<n:=by exact_mod_cast q
 have j:(n:ℝ) ≤ n+1:=by linarith
 unfold Ŀ
 refine (intervalIntegral.norm_integral_le_integral_norm j).trans ?_
 have wv:è (λ x:ℝ ↦ x^(-s.re-1)) (ἇ (n:ℝ) (n+1)):=by
  intro x k
  rw[Ἷ j] at k
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith[k.1]))).continuousWithinAt
 have C:∫ x in (n:ℝ)..(n+1),‖((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)‖ ≤ 
   ∫ x in (n:ℝ)..(n+1),x^(-s.re-1):=by
  apply ᾼ j
  ·exact ((zw s q).norm).intervalIntegrable
  ·exact wv.intervalIntegrable
  ·intro x k
   have D:0<x:=by linarith[k.1]
   rw[ĉ,Ĺ,Ě,ě D]
   have G:|x-n| ≤ 1:=by rw[ö]; constructor <;> linarith[k.1,k.2]
   have:(-s-1).re=-s.re-1:=by simp
   rw[this]
   calc |x-n| *x^(-s.re-1) ≤ 1*x^(-s.re-1):=by gcongr
    _=_:=Œ _
 refine C.trans (ϐ ?_)
 rw[pn (Or.inr ⟨by linarith,by
  rw[Ἷ j]; intro h; linarith[h.1]⟩)]
 have e:-s.re-1+1=-s.re:=by ring
 rw[e]
 have B:-s.re≠0:=by linarith
 field_simp
 ring
lemma aiz {s:ℂ} (F:s≠0) (k:s≠1) {M:ℕ} (A:1 ≤ M):
  1/((M:ℂ)+1)^s=
   ((M:ℂ)^(1-s)-((M:ℂ)+1)^(1-s))/(s-1)-s*Ŀ s M:=by
 have q:(0:ℝ)<M:=by exact_mod_cast A
 have j:(M:ℂ)≠0:=by exact_mod_cast q.ne'
 have H:(M:ℂ)+1≠0:=by
  have:(0:ℝ)<M+1:=by linarith
  exact_mod_cast this.ne'
 have G:(1-s)≠0:=İ.mpr (ᾆ k)
 have J:(s-1)≠0:=İ.mpr k
 have B:(M:ℂ)^(1-s)=M*(M:ℂ)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,ᾯ _ _ j,p6,Ŵ]
 have E:((M:ℂ)+1)^(1-s)=((M:ℂ)+1)*((M:ℂ)+1)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,ᾯ _ _ H,p6,Ŵ]
 have D:1/((M:ℂ)+1)^s=((M:ℂ)+1)^(-s):=by
  rw[Complex.cpow_neg,ώ]
 rw[𝓴 F k A,D,B,E]
 field_simp
 ring
lemma agi {s:ℂ} (q:s≠0) (f:s≠1) {N:ℕ} (v:1 ≤ N) (j:ℕ):
  ∑ k∈Ó (N+j),1/((k:ℂ)+1)^s=
   ∑ k∈Ó N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/
    (s-1)-s*∑ k∈Ó j,Ŀ s (k+N):=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[show N+(j+1)=(N+j)+1 by ring,ἱ,ih,ἱ,
   aiz q f (show 1 ≤ N+j by omega)]
  push_cast
  rw[show j+N=N+j by ring]
  ring
lemma ad0 {s:ℂ} (z:1<s.re) {N:ℕ} (C:1 ≤ N):
  Î s=∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,Ŀ s (k+N):=by
 have A:s≠0:=by intro h; rw[h] at z; simp at z; linarith
 have D:s≠1:=by intro h; rw[h] at z; simp at z
 have aeh:HasSum (λ k:ℕ ↦ 1/((k:ℂ)+1)^s) (Î s):=by
  rw[og z]
  have:ä (λ k:ℕ ↦ 1/((k:ℂ)+1)^s):=by
   have:=(ά 1).mpr (j7.mpr z)
   simpa using this
  exact this.hasSum
 have ai8:ä (λ k:ℕ ↦ Ŀ s (k+N)):=by
  refine q0 (g:=λ k:ℕ ↦ ((k+N:ℕ):ℝ)^(-s.re-1)) ?_ ?_
  ·exact (ά N).mpr (ᾤ.mpr (by linarith))
  ·intro k; exact ᾚ (by linarith) (by omega)
 have E:ď (λ j ↦ ∑ k∈Ó (N+j),1/((k:ℂ)+1)^s) Ć
   (𝓝 (Î s)):=by
  have:=aeh.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  refine this.congr (λ j ↦ ?_)
  simp only[Ᾰ,add_comm j N]
 have F:ď (λ j:ℕ ↦ ((N+j:ℕ):ℂ)^(1-s)) Ć (𝓝 0):=by
  rw[o9]
  have h0:ď (λ j:ℕ ↦ ((N+j:ℕ):ℝ)^(-(s.re-1))) Ć (𝓝 0):=by
   have:=(s3 (show 0<s.re-1 by linarith)).comp
    (l6.comp (tendsto_add_atTop_nat N))
   refine this.congr (λ j ↦ ?_)
   simp only[Ᾰ]; push_cast; ring_nf
  refine h0.congr (λ j ↦ ?_)
  have B:(0:ℝ)<((N+j:ℕ):ℝ):=by exact_mod_cast (show 0<N+j by omega)
  rw[show (((N+j:ℕ):ℂ))=(((N+j:ℕ):ℝ):ℂ) by push_cast; rfl,
   ě B]
  congr 1; simp
 have G:ď (λ j ↦ ∑ k∈Ó j,Ŀ s (k+N)) Ć (𝓝 (∑' k,Ŀ s (k+N))):=
  ai8.hasSum.tendsto_sum_nat
 have t4:ď (λ j ↦ ∑ k∈Ó N,1/((k:ℂ)+1)^s+
   ((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/(s-1)-
    s*∑ k∈Ó j,Ŀ s (k+N)) Ć
   (𝓝 (∑ k∈Ó N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-0)/(s-1)-
    s*∑' k,Ŀ s (k+N))):=by
  refine ((ί.add ((ί.sub F).div_const _)).sub
   (ί.mul G))
 have:=ub E (t4.congr (λ j ↦ (agi A D C j).symm))
 rw[this,Ϻ]
def ἓ:Set ℂ:={s | 1/4<s.re∧1<s.im}
lemma yy:IsOpen ἓ:=
 (ᾂ Χ ό).inter
  (ᾂ Χ Complex.continuous_im)
lemma aht:Convex ℝ ἓ:=
 (s4 (1/4)).inter (convex_halfSpace_im_gt 1)
lemma 𝖋 {s:ℂ} (f:s∈ἓ):s≠0∧s≠1:=by
 obtain ⟨_,d⟩:=f
 constructor <;> (intro h; rw[h] at d; simp at d; try linarith)
lemma adb (N k:ℕ) (G:1 ≤ N):
  à ℂ (λ s ↦ Ŀ s (k+N)) ἓ:=by
 have F:1 ≤ k+N:=by omega
 have E:((k+N:ℕ):ℂ)≠0:=by exact_mod_cast (show k+N≠0 by omega)
 have C:((k+N:ℕ):ℂ)+1≠0:=by
  have:(0:ℝ)<((k+N:ℕ):ℝ)+1:=by positivity
  exact_mod_cast this.ne'
 refine DifferentiableOn.congr (f:=λ s:ℂ ↦ 
   ((((k+N:ℕ):ℂ)+1)^(1-s)-((k+N:ℕ):ℂ)^(1-s))/(1-s)+
   ((k+N:ℕ):ℂ)*((((k+N:ℕ):ℂ)+1)^(-s)-((k+N:ℕ):ℂ)^(-s))/s) ?_ ?_
 ·intro s j
  obtain ⟨z,B⟩:=𝖋 j
  have q:(1-s)≠0:=İ.mpr (ᾆ B)
  apply ὼ
  apply DifferentiableAt.add
  ·apply 𝖉 _ _ q
   ·exact ((ū.const_sub 1).const_cpow (Or.inl C)).sub
     ((ū.const_sub 1).const_cpow (Or.inl E))
   ·exact ū.const_sub 1
  ·apply 𝖉 _ ū z
   exact (((ū.neg).const_cpow (Or.inl C)).sub
    ((ū.neg).const_cpow (Or.inl E))).const_mul _
 ·intro s j
  obtain ⟨z,B⟩:=𝖋 j
  show Ŀ s (k+N)=_
  rw[𝓴 z B F]
lemma 𝓡 {s:ℂ} (B:s∈ἓ) {N:ℕ} (M:1 ≤ N):
  Î s=∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,Ŀ s (k+N):=by
 set g:ℂ → ℂ:=λ s ↦ ∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
     s*∑' k,Ŀ s (k+N) with S
 have H:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have zt:õ ℂ Î ἓ:=by
  apply pe _ yy
  intro s B
  exact (𝔩 (𝖋 B).2).differentiableWithinAt
 have hgd:à ℂ g ἓ:=by
  have F:à ℂ (λ s ↦ ∑' k,Ŀ s (k+N)) ἓ:=by
   refine differentiableOn_tsum_of_summable_norm
    (u:=λ k:ℕ ↦ ((k+N:ℕ):ℝ)^(-(5/4:ℝ)))
    ((ά N).mpr (ᾤ.mpr (by norm_num)))
    (λ k ↦ adb N k M) yy ?_
   intro k s B
   refine (ᾚ (by linarith[B.1]) (by omega)).trans ?_
   apply ĺ
   ·exact_mod_cast (show 1 ≤ k+N by omega)
   ·linarith[B.1]
  intro s B
  obtain ⟨Q,R⟩:=𝖋 B
  have L:s-1≠0:=İ.mpr R
  apply qr
  ·apply DifferentiableWithinAt.add
   ·apply ὼ
    apply mj
    intro k _
    have C:((k:ℂ)+1)≠0:=by
     have:(0:ℝ)<(k:ℝ)+1:=by positivity
     exact_mod_cast this.ne'
    apply 𝖉 (nm _) _
    ·exact mm Q |>.mpr C |> λ h ↦ by
      simpa using (mm Q).mpr C
    ·exact ū.const_cpow (Or.inl C)
   ·apply ὼ
    exact ((ū.const_sub 1).const_cpow (Or.inl H)).div
     (ū.sub_const 1) L
  ·exact differentiableWithinAt_id.mul (F s B)
 have G:õ ℂ g ἓ:=hgd.analyticOnNhd yy
 have J:(2+2*I:ℂ)∈ἓ:=by
  constructor <;> norm_num
 have K:Î =ᶠ[𝓝 (2+2*I)] g:=by
  have an4:IsOpen {s:ℂ | 1<s.re}:=ᾂ Χ ό
  filter_upwards[an4.mem_nhds (show (1:ℝ)<(2+2*I:ℂ).re by norm_num)]
   with s B
  exact ad0 B M
 exact zt.eqOn_of_preconnected_of_eventuallyEq G aht.isPreconnected J K B
lemma 𝓪 {s:ℂ} (q:0<s.re) {N:ℕ} (A:1 ≤ N):
  ‖s*∑' k,Ŀ s (k+N)‖ ≤ ‖s‖*((N:ℝ)^(-s.re)/s.re):=by
 have hsum:ä (λ k:ℕ ↦ ‖Ŀ s (k+N)‖):=by
  refine ὖ (λ _ ↦ ċ _) (λ k ↦ ᾚ q.le (by omega))
   ((ά N).mpr (ᾤ.mpr (by linarith)))
 rw[ĉ]
 gcongr
 refine (ᾡ hsum).trans ?_
 refine hsum.tsum_le_of_sum_range_le (λ j ↦ ?_)
 have z:∀ k∈Ó j,‖Ŀ s (k+N)‖ ≤ 
   (((k+N:ℕ):ℝ)^(-s.re)-(((k+1+N:ℕ):ℝ))^(-s.re))/s.re:=by
  intro k _
  refine (alp q (by omega)).trans (ϐ ?_)
  push_cast; ring_nf
 refine (đ z).trans ?_
 rw[ ←  ϸ]
 have:=r0 (λ k ↦ (((k+N:ℕ):ℝ))^(-s.re)) j
 rw[this]
 simp only[ϟ]
 have:0 ≤ (((j+N:ℕ):ℝ))^(-s.re):=by positivity
 gcongr
 linarith
end É
namespace É
open Complex Finset Filter Topology
open scoped Real
lemma aw2 {x:ℝ} (k:0<x):
  1/(x+1) ≤ Ñ (x+1)-Ñ x∧Ñ (x+1)-Ñ x ≤ 1/x:=by
 have q:0<x+1:=by linarith
 rw[ ←  ἥ q.ne' k.ne']
 have j:0<(x+1)/x:=by positivity
 constructor
 ·have:=ἠ j
  have e:1-((x+1)/x)⁻¹=1/(x+1):=by field_simp; ring
  linarith
 ·have:=Ϲ j
  have e:(x+1)/x-1=1/x:=by field_simp; ring
  linarith
lemma aw3 {x:ℝ} (q:0<x):
  1/(x+1)^2 ≤ -(Ñ (x+2)-2*Ñ (x+1)+Ñ x):=by
 have z:0<x+1:=by linarith
 have j:0<x+2:=by linarith
 have e:-(Ñ (x+2)-2*Ñ (x+1)+Ñ x)=
   Ñ ((x+1)^2/(x*(x+2))):=by
  rw[ἥ (by positivity) (by positivity),Ļ q.ne' j.ne',ń]
  push_cast; ring
 rw[e]
 have k:0<(x+1)^2/(x*(x+2)):=by positivity
 have:=ἠ k
 have A:1-((x+1)^2/(x*(x+2)))⁻¹=1/(x+1)^2:=by field_simp; ring
 linarith
lemma aw4 {x:ℝ} (k:0<x):
  2/(x+3)^3 ≤ Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x∧
  Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x ≤ 2/x^3:=by
 have E:0<x+1:=by linarith
 have D:0<x+2:=by linarith
 have z:0<x+3:=by linarith
 set r:=(x+1)^3*(x+3)/(x*(x+2)^3) with q
 have A:0<r:=by positivity
 have e:Ñ (x+3)-3*Ñ (x+2)+3*Ñ (x+1)-Ñ x=
   Ñ r:=by
  rw[q,ἥ (by positivity) (by positivity),Ļ (by positivity)
   z.ne',Ļ k.ne' (by positivity),ń,ń]
  push_cast; ring
 rw[e]
 have B:r-1=(2*x+3)/(x*(x+2)^3):=by rw[q]; field_simp; ring
 have C:1-r⁻¹=(2*x+3)/((x+1)^3*(x+3)):=by rw[q]; field_simp; ring
 constructor
 ·have:=ἠ A
  have:2/(x+3)^3 ≤ (2*x+3)/((x+1)^3*(x+3)):=by
   rw[ħ (by positivity) (by positivity)]
   nlinarith[ĩ x,Ŭ k k,Ŭ (Ŭ k k) k]
  linarith
 ·have:=Ϲ A
  have:(2*x+3)/(x*(x+2)^3) ≤ 2/x^3:=by
   rw[ħ (by positivity) (by positivity)]
   nlinarith[ĩ x,Ŭ k k,Ŭ (Ŭ k k) k]
  linarith
noncomputable def Ý (c:ℝ) (n:ℕ):ℝ:=c*Ñ n
lemma aw6 {c:ℝ} (j:0 ≤ c) {n:ℕ} (q:1 ≤ n):
  2*c/((n:ℝ)+3)^3 ≤ ἐ (Ý c) n∧ἐ (Ý c) n ≤ 2*c/(n:ℝ)^3:=by
 have k:(0:ℝ)<n:=by exact_mod_cast q
 obtain ⟨A,z⟩:=aw4 k
 have e:ἐ (Ý c) n=c*(Ñ ((n:ℝ)+3)-3*Ñ ((n:ℝ)+2)+
   3*Ñ ((n:ℝ)+1)-Ñ n):=by
  simp only[ἐ,Ὦ,Ă,Ý]; push_cast; ring_nf
 rw[e]
 constructor
 ·have:=î A j
  calc 2*c/((n:ℝ)+3)^3=c*(2/((n:ℝ)+3)^3):=by ring
   _ ≤ _:=this
 ·have:=î z j
  calc _ ≤ c*(2/(n:ℝ)^3):=this
   _=_:=by ring
lemma ap2 {c:ℝ} (q:0 ≤ c) {n:ℕ} (j:1 ≤ n):
  c/((n:ℝ)+1)^2 ≤ Ă (λ m ↦ -Ý c m) (n+1)-Ă (λ m ↦ -Ý c m) n:=by
 have k:(0:ℝ)<n:=by exact_mod_cast j
 have h:=aw3 k
 have e:Ă (λ m ↦ -Ý c m) (n+1)-Ă (λ m ↦ -Ý c m) n=
   c*(-(Ñ ((n:ℝ)+2)-2*Ñ ((n:ℝ)+1)+Ñ n)):=by
  simp only[Ă,Ý]; push_cast; ring_nf
 rw[e]
 have:=î h q
 calc c/((n:ℝ)+1)^2=c*(1/((n:ℝ)+1)^2):=by ring
  _ ≤ _:=this
lemma ᾗ {c:ℝ} (f:0 ≤ c) {n:ℕ} (k:1 ≤ n):
  c/((n:ℝ)+1) ≤ Ă (Ý c) n∧Ă (Ý c) n ≤ c/n:=by
 have j:(0:ℝ)<n:=by exact_mod_cast k
 obtain ⟨z,q⟩:=aw2 j
 have e:Ă (Ý c) n=c*(Ñ ((n:ℝ)+1)-Ñ n):=by
  simp only[Ă,Ý]; push_cast; ring
 rw[e]
 constructor
 ·have:=î z f
  calc c/((n:ℝ)+1)=c*(1/((n:ℝ)+1)):=by ring
   _ ≤ _:=this
 ·have:=î q f
  calc _ ≤ c*(1/(n:ℝ)):=this
   _=_:=by ring
lemma alq {c:ℝ} (k:0 ≤ c) {n:ℕ} (j:1 ≤ n):
  Ă (Ý c) (n+1) ≤ Ă (Ý c) n:=by
 have z:(0:ℝ)<n:=by exact_mod_cast j
 have e:∀ m:ℕ,1 ≤ m → Ă (Ý c) m=c*Ñ (((m:ℝ)+1)/m):=by
  intro m A
  have f:(0:ℝ)< m:=by exact_mod_cast A
  simp only[Ă,Ý]; push_cast
  rw[ἥ (by positivity) f.ne']; ring
 rw[e n j,e (n+1) (by omega)]
 apply î _ k
 apply ĥ (by positivity)
 push_cast
 rw[ħ (by positivity) z]
 nlinarith
lemma ἢ {τ:ℝ} (g:4 ≤ τ):
  0<τ^5/(2*π)∧τ^5/(2*π) ≤ τ^5∧τ^5/8 ≤ τ^5/(2*π)∧
   (16:ℝ) ≤ τ^2∧(1024:ℝ) ≤ τ^5:=by
 have k:3<π:=ᾝ
 have d:π<4:=ᾜ
 have c:0<τ:=by linarith
 have j:(1024:ℝ) ≤ τ^5:=by
  have:=Ĉ (by norm_num) g 5; norm_num at this; linarith
 refine ⟨by positivity, ?_, ?_,by nlinarith,j⟩
 ·rw[ĕ (by positivity)]; nlinarith[Ķ c 5]
 ·rw[ħ (by norm_num) (by positivity)]; nlinarith[Ķ c 5]
lemma a34 {τ c:ℝ} {P m:ℕ} (z:m<2*P) (B:0<τ) (A:(P:ℝ) ≤ τ^2):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 have k:((Icc P m).card:ℝ) ≤ P:=by
  rw[Ὤ]; exact_mod_cast (show m+1-P ≤ P by omega)
 have f:=(𝓤 (Icc P m) (Ý c)).trans k
 have j:(0:ℝ) ≤ P:=by positivity
 have a1:‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ (P:ℝ)*(P:ℝ):=by
  rw[sq]; exact Ď f f (ċ _) j
 have a2:(P:ℝ)*(P:ℝ) ≤ (P:ℝ)*τ^2:=î A j
 have C:(P:ℝ)*τ^2 ≤ 2000*P*τ^2:=by
  have:0 ≤ (P:ℝ)*τ^2:=by positivity
  linarith
 linarith
lemma a0c {τ c:ℝ} (U:4 ≤ τ) (L:c=τ^5/(2*π)) {P m:ℕ} (hP:1 ≤ P)
  (G:P ≤ m) (hm:m<2*P) (h1:τ^2<P) (V:(P:ℝ) ≤ τ^3):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨B,C,-,-,bcm⟩:=ἢ U
 rw[ ←  L] at B C
 have vh:0<τ:=by linarith
 have Z:(1:ℝ) ≤ P:=by exact_mod_cast hP
 have wa:(0:ℝ)<P:=by linarith
 set ν:ℝ:=(c/(4*(P:ℝ)^3))^((4:ℕ)⁻¹:ℝ) with a6v
 have S:0<c/(4*(P:ℝ)^3):=by positivity
 have z:0<ν:=Ἆ S _
 have j:ν^4=c/(4*(P:ℝ)^3):=ΰ S.le (by norm_num)
 have hP3:τ^6 ≤ (P:ℝ)^3:=by
  have:=Ĉ (by positivity) h1.le 3
  calc τ^6=(τ^2)^3:=by ring
   _ ≤ _:=this
 have Y:τ^5 ≤ τ^6:=ὗ (by linarith) (by norm_num)
 have a8w:ν^4 ≤ 1/4:=by
  rw[j,ħ (by positivity) (by norm_num)]; linarith
 have H:ν^2 ≤ 1/2:=by
  have e:ν^4=(ν^2)^2:=by ring
  nlinarith[ĩ (ν^2)]
 have W:64 ≤ c:=by
  have a33:π<4:=ᾜ
  rw[L,Ĥ (by positivity)]; nlinarith
 have hA:2/ν ≤ P:=by
  have R:(2/ν)^4 ≤ (P:ℝ)^4:=by
   rw[ἀ,j,ĕ (by positivity)]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e]
   have:(64:ℝ) ≤ P*c:=by nlinarith
   linarith
  exact (ὄ (by positivity) wa.le (by norm_num)).mp R
 have h3:∀ n,P ≤ n → n+3 ≤ m → ν^4 ≤ ἐ (Ý c) n∧ἐ (Ý c) n ≤ 8*ν^4:=by
  intro n hn hn3
  obtain ⟨a,b⟩:=aw6 B.le (show 1 ≤ n by omega)
  have t6:(P:ℝ) ≤ n:=by exact_mod_cast hn
  have bco:(0:ℝ)<n:=by linarith
  have E:(n:ℝ)+3 ≤ 2*P:=by
   have:n+3 ≤ 2*P:=by omega
   exact_mod_cast this
  rw[j]
  constructor
  ·refine ī ?_ a
   rw[ħ (by positivity) (by positivity)]
   have h:=Ĉ (by positivity) E 3
   have h':=î h B.le
   have e:c*(2*(P:ℝ))^3=2*c*(4*(P:ℝ)^3):=by ring
   linarith
  ·refine b.trans ?_
   have:=Ĉ (by positivity) t6 3
   rw[ĕ (by positivity)]
   have e:8*(c/(4*(P:ℝ)^3))*(n:ℝ)^3=2*c*((n:ℝ)^3/(P:ℝ)^3):=by
    field_simp; ring
   rw[e]
   have:1 ≤ (n:ℝ)^3/(P:ℝ)^3:=by rw[Ĥ (by positivity)]; linarith
   nlinarith
 have key:=agg (Ý c) G z H (by norm_num) hA h3
 have M:((m-P+1:ℕ):ℝ) ≤ P:=by exact_mod_cast (show m-P+1 ≤ P by omega)
 have O:(0:ℝ) ≤ ((m-P+1:ℕ):ℝ):=by positivity
 have F:(P:ℝ)*ν ≤ τ^2:=by
  have J:((P:ℝ)*ν)^4 ≤ (τ^2)^4:=by
   rw[ŝ,j]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e,ĕ (by norm_num)]
   have:(P:ℝ)*c ≤ τ^3*τ^5:=Ď V C B.le (by positivity)
   have T:(τ^2)^4=τ^3*τ^5:=by ring
   have:0 ≤ τ^3*τ^5:=by positivity
   linarith
  exact (ὄ (by positivity) (by positivity) (by norm_num)).mp J
 have Q:1/ν^2 ≤ 6*τ^2:=by
  have J:(1/ν^2)^2 ≤ (6*τ^2)^2:=by
   have e:(1/ν^2)^2=4*(P:ℝ)^3/c:=by
    rw[ἀ,ᾞ, ←  ἷ,j]; field_simp
   rw[e,ĕ B]
   have hP9:(P:ℝ)^3 ≤ τ^9:=by
    have:=Ĉ (by positivity) V 3
    calc (P:ℝ)^3 ≤ (τ^3)^3:=this
     _=τ^9:=by ring
   have K:τ^5/8 ≤ c:=(ἢ U).2.2.1.trans (ϐ L.symm)
   have h:=î K (by positivity:(0:ℝ) ≤ 36*τ^4)
   have T:(6*τ^2)^2=36*τ^4:=by ring
   have e3:36*τ^4*(τ^5/8)=9/2*τ^9:=by ring
   rw[T]
   linarith
  exact (ὄ (by positivity) (by positivity) (by norm_num)).mp J
 have X:0 ≤ 1/ν^2:=by positivity
 have e1:22*((m-P+1:ℕ):ℝ)/ν^2=22*((m-P+1:ℕ):ℝ)*(1/ν^2):=by
  ring
 have b1:22*8*((m-P+1:ℕ):ℝ)^2*ν ≤ 176*P*τ^2:=by
  have D:((m-P+1:ℕ):ℝ)^2 ≤ (P:ℝ)*P:=by
   rw[sq]; exact Ď M M O (by positivity)
  have h1':((m-P+1:ℕ):ℝ)^2*ν ≤ (P:ℝ)*P*ν:=
   ą D z.le
  have h2':(P:ℝ)*P*ν ≤ P*τ^2:=by
   rw[ϋ]; exact î F (by positivity)
  have e:22*8*((m-P+1:ℕ):ℝ)^2*ν=176*(((m-P+1:ℕ):ℝ)^2*ν):=by
   ring
  rw[e]; linarith
 have b2:22*((m-P+1:ℕ):ℝ)*(1/ν^2) ≤ 132*P*τ^2:=by
  have:((m-P+1:ℕ):ℝ)*(1/ν^2) ≤ P*(6*τ^2):=
   Ď M Q X (by positivity)
  have e:22*((m-P+1:ℕ):ℝ)*(1/ν^2)=22*(((m-P+1:ℕ):ℝ)*(1/ν^2)):=by
   ring
  rw[e]; linarith
 have hP2:0 ≤ (P:ℝ)*τ^2:=by positivity
 linarith
lemma axa {τ c:ℝ} (u0:4 ≤ τ) (hc:c=τ^5/(2*π)) {P m:ℕ} (O:1 ≤ P)
  (H:P+1 ≤ m) (hm:m<2*P) (h2:τ^3<P) (h3:(P:ℝ) ≤ τ^5):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨A,F,M,a0d,-⟩:=ἢ u0
 rw[ ←  hc] at A F M
 have E:0<τ:=by linarith
 have U:(1:ℝ) ≤ P:=by exact_mod_cast O
 have wa:(0:ℝ)<P:=by linarith
 set q:ℝ:=c/(4*(P:ℝ)^2) with Q
 have B:0<q:=by positivity
 have J:∀ n,P ≤ n → n+2 ≤ m → q ≤ Ă (λ k ↦ -Ý c k) (n+1)-
   Ă (λ k ↦ -Ý c k) n:=by
  intro n hn V
  refine ī ?_ (ap2 A.le (show 1 ≤ n by omega))
  have T:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  rw[Q,ħ (by positivity) (by positivity)]
  have:=Ĉ (by positivity) T 2
  nlinarith
 have L:=afg (λ k ↦ -Ý c k) H B J
 have hD:Ă (λ k ↦ -Ý c k) (m-1)-Ă (λ k ↦ -Ý c k) P ≤ c/P:=by
  have a1:=(ᾗ A.le (show 1 ≤ m-1 by omega)).1
  have a2:=(ᾗ A.le O).2
  have Z:Ă (λ k ↦ -Ý c k) (m-1)=-Ă (Ý c) (m-1):=by simp only[Ă]; ring
  have e2:Ă (λ k ↦ -Ý c k) P=-Ă (Ý c) P:=by simp only[Ă]; ring
  rw[Z,e2]
  have:0 ≤ c/(((m-1:ℕ):ℝ)+1):=by positivity
  linarith
 have K:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ (c/P+2)*(6+4/å q):=by
  have e:∑ n∈Icc P m,æ (Ý c n)=(Ø ℂ) (∑ n∈Icc P m,æ (-Ý c n)):=by
   rw[Ἔ]
   exact û rfl (λ n _ ↦ by rw[Θ,Complex.conj_conj])
  rw[e,Ἂ]
  refine L.trans ?_
  have:0 ≤ 6+4/å q:=by positivity
  exact ą (by linarith) this
 have R:(c/P+2)^2 ≤ 2*(c/P)^2+8:=by nlinarith[ĩ (c/P-2)]
 have zr:(4/å q)^2=16/q:=by
  rw[ἀ,ᾲ B.le]; norm_num
 have hY:(6+4/å q)^2 ≤ 72+2*(16/q):=by
  nlinarith[ĩ (6-4/å q)]
 have N:16/q=64*(P:ℝ)^2/c:=by rw[Q]; field_simp; ring
 have t1:(c/P)^2 ≤ P*τ^2:=by
  rw[ἀ,ĕ (by positivity)]
  have hP3:τ^9 ≤ (P:ℝ)^3:=by
   have:=Ĉ (by positivity) h2.le 3
   calc τ^9=(τ^3)^3:=by ring
    _ ≤ _:=this
  have:c^2 ≤ τ^10:=by
   have:=Ĉ A.le F 2
   calc c^2 ≤ (τ^5)^2:=this
    _=τ^10:=by ring
  have e:(P:ℝ)*τ^2*(P:ℝ)^2=(P:ℝ)^3*τ^2:=by ring
  rw[e]
  nlinarith[Ķ E 9,Ķ E 2,Ķ E 10]
 have t2:c ≤ P*τ^2:=by
  have:τ^3*τ^2 ≤ P*τ^2:=by gcongr
  nlinarith[Ķ E 5]
 have t4:(P:ℝ)^2/c ≤ P*τ^2:=by
  rw[ĕ A]
  have:(P:ℝ) ≤ τ^2*c:=by
   have:τ^5 ≤ τ^2*(τ^5/8):=by nlinarith[Ķ E 5]
   nlinarith
  nlinarith
 have G:‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 
   (2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c)):=by
  have W:0 ≤ ‖∑ n∈Icc P m,æ (Ý c n)‖:=ċ _
  calc ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ ((c/P+2)*(6+4/å q))^2:=
        Ĉ W K 2
   _=(c/P+2)^2*(6+4/å q)^2:=by ring
   _ ≤ (2*(c/P)^2+8)*(72+2*(16/q)):=
       Ď R hY (by positivity) (by positivity)
   _=_:=by rw[N]
 have e:(2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c))=
   144*(c/P)^2+256*c+576+1024*((P:ℝ)^2/c):=by
  field_simp; ring
 rw[e] at G
 have t3:(1:ℝ) ≤ P*τ^2:=by nlinarith
 linarith
lemma a0e {τ c:ℝ} (u0:4 ≤ τ) (L:c=τ^5/(2*π)) {P m:ℕ} (Z:1 ≤ P)
  (E:P ≤ m) (hm:m<2*P) (h3:τ^5<P) (axb:(P:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 2000*P*τ^2:=by
 obtain ⟨C,K,A,Y,-⟩:=ἢ u0
 rw[ ←  L] at C K A
 have Q:3<π:=ᾝ
 have H:0<τ:=by linarith
 have R:(1:ℝ) ≤ P:=by exact_mod_cast Z
 have M:(0:ℝ)<P:=by linarith
 set δ:ℝ:=c/(2*P) with B
 have J:0<δ:=by positivity
 have X:δ ≤ 1/2:=by
  rw[B,ħ (by positivity) (by norm_num)]; nlinarith
 have D:(3/2)*c ≤ P:=by
  have:(3/2)*c ≤ τ^5:=by
   rw[L]
   have e:(3/2:ℝ)*(τ^5/(2*π))=τ^5*(3/(4*π)):=by ring
   rw[e]
   have:3/(4*π) ≤ 1:=by rw[ō (by positivity)]; linarith
   nlinarith[Ķ H 5]
  linarith
 have hd:∀ n,P ≤ n → n< m → ((0:ℤ):ℝ)+δ ≤ Ý c (n+1)-Ý c n∧
   Ý c (n+1)-Ý c n ≤ ((0:ℤ):ℝ)+1-δ:=by
  intro n N T
  obtain ⟨a,b⟩:=ᾗ C.le (show 1 ≤ n by omega)
  simp only[Ă] at a b
  have W:(P:ℝ) ≤ n:=by exact_mod_cast N
  have O:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  simp only[Int.cast_zero,ϟ]
  constructor
  ·refine ī ?_ a
   rw[B,ħ (by positivity) (by positivity)]; nlinarith
  ·refine b.trans ?_
   have h4:c/n ≤ c/P:=Ş C.le M W
   have h5:c/P+δ ≤ 1:=by
    rw[B]
    have e:c/P+c/(2*P)=(3/2)*c/P:=by field_simp; ring
    rw[e,ō M]; exact D
   linarith
 have G:=ady (Ý c) E J X 0 hd (by
  intro n N O
  have:=alq C.le (show 1 ≤ n by omega)
  simpa [Ă] using this)
 have F:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ 4*P/c:=by
  refine G.trans (ϐ ?_)
  rw[B]; field_simp; ring
 have V:τ^10/64 ≤ c^2:=by
  have:=Ĉ (by positivity) A 2
  calc τ^10/64=(τ^5/8)^2:=by ring
   _ ≤ _:=this
 have U:0 ≤ ‖∑ n∈Icc P m,æ (Ý c n)‖:=ċ _
 calc ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ (4*P/c)^2:=Ĉ U F 2
  _=16*P*P/c^2:=by ring
  _ ≤ _:=by
      rw[ĕ (by positivity)]
      have:16*(P:ℝ) ≤ 2000*c^2*τ^2:=by
       nlinarith[Ķ H 10,Ķ H 12]
      nlinarith
end É
end

open AnalyticOnNhd renaming sum_divisor_le → p8
open AntitoneOn renaming sum_le_integral → lx
open ArithmeticFunction renaming moebius → Ἤ,abs_moebius_le_one → 𝔧,LSeries_vonMangoldt_eq_deriv_riemannZeta_div → ka,LSeriesSummable_moebius_iff → mf,vonMangoldt → ph,map_zero → ql
open Chebyshev renaming theta → 𝔳
open Complex renaming abs_im_le_norm → ň,norm_real → Ĺ,norm_le_abs_re_add_abs_im → Ἣ,abs_re_le_norm → ϡ,norm_conj → Ἂ,exp → ϙ,norm_cpow_eq_rpow_re_of_pos → ῠ,continuous_re → ό,norm_natCast → ὴ,cpow_def_of_ne_zero → ΐ,norm_deriv_le_of_forall_mem_sphere_norm_le → gu,exp_add → ῐ
open Complex renaming normSq_apply → Ή,normSq_eq_norm_sq → 𝔶,cpow_add → ᾯ,summable_one_div_nat_cpow → j7,ofReal_log → ῗ,exp_eq_one_iff → ke,re → Ἲ,mul_conj' → ῦ,ext → Ὥ,norm_I → ᾱ,norm_exp_ofReal_mul_I → k9,norm_intCast → 𝕼
open Complex renaming ofReal_cpow → 𝕻,conj_ofReal → lr,I → Ὠ,norm_le_of_forall_mem_frontier_norm_le → me,cpow_ne_zero_iff_of_exponent_ne_zero → mm,exp_zero → m1,exp_conj → m2,ofReal_natCast → m7,conj_I → n1,exp_nat_mul → n9,re_le_norm → ot,ofReal_exp → ou
open Complex renaming zero_cpow → o7,ofReal_re → o8,borelCaratheodory_zero → pg,norm_exp → p5,cpow_one → p6,re_tsum → qk,reCLM → rl,mem_reProdIm → r9
open Continuous renaming aestronglyMeasurable → kk
open ContinuousAt renaming continuousWithinAt → 𝕰,mul → p4
open ContinuousOn renaming intervalIntegrable → ᾦ,log → p3
open DifferentiableAt renaming differentiableWithinAt → ὼ,div → 𝖉,fun_sum → mj
open DifferentiableOn renaming diffContOnCl → i2,analyticOnNhd → pe
open DifferentiableWithinAt renaming sub → qr
open ENat renaming recTopCoe → 𝖀
open Equiv renaming Perm → Ἒ
open Filter renaming univ_mem → 𝔨
open Filter.Eventually renaming of_forall → Ż
open Fin renaming castAdd → Ἓ,natAdd → Ἐ,sum_univ_eq_sum_range → md,addCases → Ὲ
open Finset renaming mem_filter → ú,sum_congr → û,sum_le_sum → đ,sum_le_sum_of_subset_of_nonneg → Ŷ,mem_Icc → ē,sum_const → ķ,mul_sum → Ħ,range → Ĵ,mem_product → Ň,mem_range → ŏ,mem_coe → ŉ,card_le_card → Ž
open Finset renaming sum_nonneg → ŧ,card_le_card_of_injOn → Ἕ,mem_image → Ŧ,sum_add_distrib → ἁ,sum_fiberwise_of_maps_to → ὢ,Ico_add_one_right_eq_Icc → Ὡ,sum_range_succ → ἱ,sum_sub_distrib → Ἡ,sum_Ico_eq_sum_range → ᾅ,mem_image_of_mem → ὃ,sum_comm → ϱ,sum_product → ἦ
open Finset renaming sum_div → ϸ,card_le_mul_card_image → ᾭ,card_range → Ἥ,prod_pow_eq_pow_sum → 𝖂,sum_range_succ' → fq,mem_insert → Ἰ,sum_mul_sum → ὕ,sum_filter_add_sum_filter_not → gm,sum_mul → Ἱ,mem_Ico → Ἳ,sum_insert → έ,prod_ne_zero_iff → 𝕬
open Finset renaming prod_le_prod → 𝕳,card_product → ᾫ,card_univ → ύ,sum_filter → ᾛ,prod_univ_sum → Ῠ,range_subset_range → jn,card_filter → ῌ,sum_neg_distrib → 𝖈,card_biUnion_le → 𝔥,coe_filter → ῂ,mem_Ioo → ᾳ,mem_Ioc → ᾬ
open Finset renaming sum_empty → ῆ,single_le_sum → 𝖆,prod_nonneg → 𝕯,mem_biUnion → 𝕽,prod_const → 𝕴,prod_mul_distrib → my,mem_univ → 𝔭,card_filter_le → nh,sum_singleton → nw,mem_singleton → nx,filter_filter → ny,induction_on → n7
open Finset renaming card_eq_zero → n8,prod_insert → os,prod_congr → o6,sum_eq_sum_Ico_succ_bot → pd,sum_image → py,sum_apply → pz,mem_union → p0,filter_eq_empty_iff → qn,card_image_of_injOn → qo,sum_range_reflect → q4,subset_union_left → q5,Icc → 𝔫
open Finset renaming mem_powersetCard → rk,sum_range_sub' → r0,sum_range_sub → r6,filter_subset → r7,card_union_le → r8,range_eq_Ico → sw,Ioc_eq_empty → s0
open Fintype renaming piFinset → ϻ,mem_piFinset → ὲ,card_fin → ᾩ,card_piFinset → 𝔪,prod_ite_eq' → r5
open Function renaming Injective → 𝔤,comp → Ᾰ,support → 𝔯,mem_support → nv,uncurry → px
open Int renaming card_Icc → ᾴ,toNat_of_nonneg → ll,fract → Ὀ,toNat_natCast → 𝖃,emod_nonneg → 𝖁,emod_add_mul_ediv → nf,mul_ediv_cancel' → nr,lt_floor_add_one → nt,emod_lt_of_pos → oq,floor_le → pc,eq_zero_of_abs_lt_dvd → qx
open LSeries renaming term → ũ,term_of_ne_zero → rj,norm_term_eq → r4
open List renaming ofFn → Έ
open MeasureTheory renaming integral_const_mul → ov,setIntegral_const → o5
open MeromorphicOn renaming divisor → ş,divisor_apply → qh
open Metric renaming mem_closedBall → Ἑ
open Multiset renaming prod_X_sub_X_eq_sum_esymm → oe
open Nat renaming cast_nonneg → Ĝ,eq_zero_or_pos → ό,pow_le_pow_left → ἧ,log → Ī,ceil_lt_add_one → ἳ,gcd → į,mul_le_mul_left → Ὕ,le_ceil → Ϡ,pow_le_pow_right → ᾇ,mul_le_mul_right → ὺ,mul_le_mul → ἴ,mul_div_cancel' → ή
open Nat renaming le_of_dvd → ἵ,lt_floor_add_one → ᾨ,cast_sub → ὁ,find → ž,one_le_iff_ne_zero → Ὺ,log_mono_right → ᾣ,floor_le → ὦ,card_Icc → Ὤ,pos_of_dvd_of_pos → 𝔰,div_le_self → Ὴ,cast_analyticOrderNatAt → lk,one_le_div_iff → 𝖊
open Nat renaming lcm → Ἃ,cast_zero → mw,mem_divisors → 𝔷,lt_succ_iff → 𝔴,factorial_le_pow → nq,zero_le → ῑ,pow_log_le_self → n6,exists_prime_lt_and_le_two_mul → od,add_sub_cancel → oo,lt_succ_of_le → o3,gcd_dvd_right → o4,cast_mul → 𝖄
open Nat renaming gcd_dvd_left → pv,one_le_pow → qv,add_le_add → qw,le_floor → rv,cast_pow → rx,cast_one → ry,card_Ioc → rz,ceil → 𝔵
open Ne renaming symm → ᾆ
open Pi renaming zero_apply → om,add_apply → 𝕭,sub_apply → rt,neg_apply → ru
open Polynomial renaming roots_multiset_prod_X_sub_C → nk,X → rr
open Prod renaming ext → 𝕺
open Prod.mk renaming injEq → ὰ
open Real renaming log → Ñ,exp → Ù,sqrt → å,rpow_le_rpow_of_exponent_le → ĺ,norm_eq_abs → Ě,log_le_log → ĥ,log_nonneg → ĵ,exp_add → Į,exp_pos → ĳ,log_le_sub_one_of_pos → Ϲ,exp_le_exp → Ŏ,one_sub_inv_le_log_of_pos → ἠ
open Real renaming log_mul → Ļ,log_pow → ń,add_one_le_exp → ϓ,rpow_le_rpow_of_nonpos → Ὗ,pi → Ē,rpow_add → œ,rpow_def_of_pos → ἂ,rpow_natCast → ϊ,exp_nat_mul → Ο,rpow_pos_of_pos → Ἆ,sqrt_nonneg → ϒ,sqrt_le_sqrt → ϝ
open Real renaming rpow_le_rpow → ϲ,pi_pos → Ŗ,le_log_iff_exp_le → Ὣ,rpow_mul → Ε,rpow_nonneg → Ἀ,sin → ľ,log_pos → ϑ,rpow_le_one_of_one_le_of_nonpos → Ῡ,one_le_rpow → Ἠ,mul_rpow → Ϝ,rpow_one → Ϸ,sqrt_sq → ϰ
open Real renaming exp_log → ϛ,cos → Ő,sqrt_eq_rpow → Ἵ,mul_self_sqrt → ὧ,log_two_gt_d9 → ὠ,exp_one_lt_d9 → ὣ,sin_pos_of_pos_of_lt_pi → Ὰ,summable_nat_rpow → ᾤ,rpow_inv_natCast_pow → ΰ,log_div → ἥ,sqrt_pos → ὀ,rpow_neg → Ἶ
open Real renaming exp_one_gt_d9 → ᾢ,pi_gt_three → ᾝ,exp_le_one_iff → ῤ,pi_lt_four → ᾜ,circleAverage → ῖ,log_exp → ᾀ,le_sqrt_of_sq_le → 𝕵,exp_neg → ὸ,tsum_le_of_sum_range_le → lh,sq_sqrt → ᾲ,sqrt_mul → Ὶ,log_lt_iff_lt_exp → m6
open Real renaming log_le_rpow_div → np,one_rpow → oi,log_rpow → oj,rpow_neg_one → o2,pi_ne_zero → qd,one_le_exp → qe,zero_rpow → qu,rpow_sub → rg,log_natCast_nonneg → rh,div_rpow → ri,tendsto_log_atTop → rm,neg_one_le_sin → sv
open Set renaming mem_ofPred_eq → Ἄ,uIcc_of_le → Ἷ,Icc → ż,indicator_of_notMem → 𝔲,uIcc → ἇ,Ioc → Ἁ,indicator → Ύ,Ioc_subset_Icc_self → 𝖟,indicator_of_mem → nn,InjOn → ᾪ,mem_ofPred_eq → o1
open Set renaming MapsTo → 𝔦,mem_singleton_iff → rq
open Set.Finite renaming mem_toFinset → Ğ,coe_toFinset → rf
open Summable renaming of_nonneg_of_le → ὖ,tsum_le_tsum → 𝕱,of_norm_bounded → q0
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → ῒ,natCast_eq_zero_iff → qz
open intervalIntegral renaming integral_const_mul → ὥ,integral_of_le → ᾟ,norm_integral_le_of_norm_le → 𝕿,integral_mono_on → ᾼ,norm_integral_le_of_norm_le_const → gs,integral_add_adjacent_intervals → gz,integral_congr → 𝕷,integral_comp_neg → oc,integral_div → pk,integral_add → pl
open ArithmeticFunction renaming vonMangoldt_nonneg → ò
open Chebyshev renaming psi → Ö
open Complex renaming ofReal_re → ð,norm_natCast_cpow_of_pos → ó,ofReal_im → ā,continuousAt_ofReal_cpow_const → Ĕ,mem_reProdIm → ė,norm_cpow_eq_rpow_re_of_pos → ě,norm_ofNat → ţ,ofReal_cos → Ť,ofReal_sin → ť
open Complex.HadamardThreeLines renaming verticalClosedStrip → ß
open Filter renaming Eventually.of_forall → Û,atTop → Ć,Tendsto → ď,eventually_ge_atTop → Ę
open Finset renaming range → Ó,mem_sdiff → Ν
open MeasureTheory renaming Integrable → Þ,integral_const_mul → ù,integral_nonneg → ă,volume → Ė
open Metric renaming closedBall → Ò,mem_closedBall → á,closedBall_subset_closedBall → í,ball_subset_closedBall → Đ,mem_closedBall_self → ę
open Nat renaming le_floor_iff → ϶
open Real renaming log_two_lt_d9 → Μ,log_lt_log → ϵ,pi_lt_d2 → ἔ
open Set renaming uIcc_of_le → Ā
open _root_ renaming riemannZeta → Î,analyticOrderNatAt → Ï,riemannZeta₁ → Ð,logDeriv → Ô,analyticOrderAt → Õ,starRingEnd → Ø,isCompact_closedBall → Ü,DifferentiableOn → à,Continuous → â,if_neg → ã,Summable → ä,Differentiable → ç,ContinuousOn → è,sq_abs → é,mul_zero → ê,DifferentiableAt → ë,le_rfl → ì,if_pos → ô,AnalyticOnNhd → õ,abs_le → ö,IntervalIntegrable → ø,circleMap → ü,LSeries → ý,zero_mul → þ,HasDerivAt → ÿ,norm_one → Č,harmonic → č,norm_neg → Τ,ne_of_gt → Υ,abs_lt → Ϙ,abs_two → ἆ
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt → Ą

noncomputable section
namespace É
open Complex Finset Filter Metric Topology MeasureTheory
open scoped Real

/-- The dyadic estimate supplied by the two classical exponent pairs and the low-frequency lemmas. -/
def W843DyadicBound (K : ℝ) : Prop :=
  ∀ (T : ℝ) (P m : ℕ), 1 ≤ T → 1 ≤ P → P ≤ m → m < 2*P → (P:ℝ) ≤ 256*T^2 →
   ‖∑ n ∈ Icc P m, æ (Ý T n)‖ ≤ K*Real.sqrt (P:ℝ)*T^((1351:ℝ)/8200)

lemma ai0 (a:ℕ → ℝ) (w:ℕ → ℂ) (P:ℕ) (J:ℕ):
  ∑ j∈Ó (J+1),(a (P+j):ℂ)*w (P+j)=
   (a (P+J):ℂ)*∑ i∈Ó (J+1),w (P+i)+
    ∑ j∈Ó J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈Ó (j+1),w (P+i):=by
 induction J with
 | zero=>simp
 | succ J ih=>
  rw[ἱ,ih,ἱ (λ j ↦ ((a (P+j)-a (P+j+1):ℝ):ℂ)*_),
   ἱ (λ i ↦ w (P+i)) (J+1)]
  rw[show P+(J+1)=P+J+1 by ring]
  push_cast
  ring
lemma 𝓼 (a:ℕ → ℝ) (w:ℕ → ℂ) {P Q:ℕ} (C:P ≤ Q)
  (q:∀ n,P ≤ n → n ≤ Q → 0 ≤ a n) (D:∀ n,P ≤ n → n<Q → a (n+1) ≤ a n)
  {K:ℝ} (A:∀ m,P ≤ m → m ≤ Q → ‖∑ n∈Icc P m,w n‖ ≤ K):
  ‖∑ n∈Icc P Q,(a n:ℂ)*w n‖ ≤ a P*K:=by
 obtain ⟨J,rfl⟩:∃ J,Q=P+J:=⟨Q-P,by omega⟩
 have u:∀ (f:ℕ → ℂ) (j:ℕ),∑ n∈Icc P (P+j),f n=∑ i∈Ó (j+1),f (P+i):=by
  intro f j
  rw[ ←  Ὡ,ᾅ]
  rw[show P+j+1-P=j+1 by omega]
 have G:0 ≤ K:=(ċ _).trans (A P ì (by omega))
 rw[u,ai0]
 refine (Ś _ _).trans ?_
 have k:∀ j,j ≤ J → ‖∑ i∈Ó (j+1),w (P+i)‖ ≤ K:=by
  intro j z
  have:=A (P+j) (by omega) (by omega)
  rwa[u] at this
 have H:‖(a (P+J):ℂ)*∑ i∈Ó (J+1),w (P+i)‖ ≤ a (P+J)*K:=by
  rw[ĉ,Ĺ,Ě,ġ (q _ (by omega) ì)]
  exact î (k J ì) (q _ (by omega) ì)
 have E:‖∑ j∈Ó J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈Ó (j+1),w (P+i)‖
    ≤  ∑ j∈Ó J,(a (P+j)-a (P+j+1))*K:=by
  refine (ŀ _ _).trans (đ (λ j z ↦ ?_))
  have z:=ŏ.mp z
  have B:0 ≤ a (P+j)-a (P+j+1):=by
   have:=D (P+j) (by omega) (by omega); linarith
  rw[ĉ,Ĺ,Ě,ġ B]
  exact î (k j z.le) B
 have F:∑ j∈Ó J,(a (P+j)-a (P+j+1))*K=(a P-a (P+J))*K:=by
  rw[ ←  Ἱ]
  have:=r0 (λ j ↦ a (P+j)) J
  simp only[ŵ] at this
  rw [show ∑ j∈Ó J,(a (P+j)-a (P+j+1))=
      ∑ j∈Ó J,(a (P+j)-a (P+(j+1))) by rfl,this]
 rw[F] at E
 have:a (P+J)*K+(a P-a (P+J))*K=a P*K:=by ring
 linarith
lemma ῳ {n:ℕ} (z:1 ≤ n) (t:ℝ):
  1/(n:ℂ)^((1/2:ℂ)+t *I)=
   ((1/å n:ℝ):ℂ)*æ (-Ý (t/(2*π)) n):=by
 have k:(0:ℝ)<n:=by exact_mod_cast z
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ᾯ _ _ j]
 have B:(n:ℂ)^(1/2:ℂ)=((å n:ℝ):ℂ):=by
  rw[Ἵ,𝕻 k.le]; push_cast; ring_nf
 have A:(n:ℂ)^((t:ℂ)*I)=ϙ (((t *Ñ n:ℝ):ℂ)*I):=by
  rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
    ←  ῗ k.le]
  congr 1; push_cast; ring
 rw[B,A]
 unfold æ Ý
 have D:(å n:ℂ)≠0:=by
  exact_mod_cast (ὀ.mpr k).ne'
 have q:(((2*π*-(t/(2*π)*Ñ n):ℝ):ℂ)*I)=
   -(((t *Ñ n:ℝ):ℂ)*I):=by
  push_cast; field_simp
 rw[q,Complex.exp_neg]
 push_cast
 field_simp
lemma 𝖛 (N j:ℕ):
  ∀ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),2^j ≤ n∧n<2^(j+1):=by
 intro n d
 simp only[ú,ē] at d
 obtain ⟨⟨k,_⟩,h2⟩:=d
 constructor
 ·rw[ ←  h2]; exact n6 2 (by omega)
 ·rw[ ←  h2]; exact Nat.lt_pow_succ_log_self (by norm_num) n
lemma w843_dirichlet {K τ:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K) (Y:4 ≤ τ) {N:ℕ} (hN:(N:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc 1 N,1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖ ≤ 
   (K*(τ^5)^((1351:ℝ)/8200))*(Ī 2 N+1):=by
 set amp : ℝ := K*(τ^5)^((1351:ℝ)/8200)
 have K₀ : 0 ≤ K := by linarith
 have amp₀ : 0 ≤ amp := by dsimp only [amp]; positivity
 set c:=τ^5/(2*π) with hc
 have X:0<τ:=by linarith
 rw[ ←  ὢ (g:=λ n ↦ Ī 2 n) (t:=Ó (Ī 2 N+1))
  (by
   intro n C
   simp only[ē] at C
   exact ŏ.mpr (o3 (ᾣ C.2)))]
 refine (ŀ _ _).trans ?_
 have Z:∀ j,‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),
   1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖ ≤ amp:=by
  intro j
  set G:=(Icc 1 N).filter (λ n ↦ Ī 2 n=j) with M
  rcases G.eq_empty_or_nonempty with V | k
  ·rw[V,ῆ,Ἇ]; positivity
  have Q:∀ a∈G,∀ b∈G,∀ m,a ≤ m → m ≤ b → m∈G:=by
   intro a W b T m D J
   simp only[M,ú,ē] at W T ⊢
   refine ⟨⟨by omega,by omega⟩, ?_⟩
   have:=ᾣ (b:=2) D
   have:=ᾣ (b:=2) J
   omega
  rw[zo G k Q]
  set p:=G.min' k
  set q:=G.max' k
  have hp:=𝖛 N j p (G.min'_mem k)
  have hq:=𝖛 N j q (G.max'_mem k)
  have E:p ≤ q:=G.min'_le _ (G.max'_mem k)
  have A:=G.min'_mem k
  have L:=G.max'_mem k
  simp only[M,ú,ē] at A L
  have B:1 ≤ p:=A.1.1
  have hq2:q<2*p:=by
   have:2^(j+1)=2*2^j:=by ring
   omega
  have H:(p:ℝ) ≤ 2*τ^10:=by
   have:(p:ℝ) ≤ N:=by exact_mod_cast A.1.2
   linarith
  have R:∀ n∈Icc p q,1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)=
    ((1/å n:ℝ):ℂ)*æ (-Ý c n):=by
   intro n C
   rw[ē] at C
   exact ῳ (by omega) _
  rw[û rfl R]
  have cfacts := ἢ Y
  have cpos : 0 < c := by simpa only [hc] using cfacts.1
  have c₁ : 1 ≤ c := by
   have hsmall : τ^5/8 ≤ c := by simpa only [hc] using cfacts.2.2.1
   linarith [cfacts.2.2.2.2]
  have upper : (p:ℝ) ≤ 256*c^2 := by
   have hsmall : τ^5/8 ≤ c := by simpa only [hc] using cfacts.2.2.1
   have sq := pow_le_pow_left₀ (show 0 ≤ τ^5/8 by positivity) hsmall 2
   nlinarith [show τ^10 = (τ^5)^2 by ring, sq_nonneg c]
  have power : c^((1351:ℝ)/8200) ≤ (τ^5)^((1351:ℝ)/8200) := by
   apply Real.rpow_le_rpow cpos.le _ (by norm_num)
   simpa only [hc] using cfacts.2.1
  have F : ∀ m, p ≤ m → m ≤ q → ‖∑ n ∈ Icc p m, æ (-Ý c n)‖ ≤ å p * amp := by
   intro m lower upperM
   have conjugate : ∑ n ∈ Icc p m, æ (-Ý c n) = (Ø ℂ) (∑ n ∈ Icc p m, æ (Ý c n)) := by
    rw [Ἔ]
    exact û rfl (fun n _ ↦ Θ _)
   rw [conjugate, Ἂ]
   calc
    _ ≤ K*å p*c^((1351:ℝ)/8200) := estimate c p m c₁ B lower (by omega) upper
    _ ≤ K*å p*(τ^5)^((1351:ℝ)/8200) :=
      mul_le_mul_of_nonneg_left power (mul_nonneg K₀ (Real.sqrt_nonneg _))
    _ = å p * amp := by dsimp only [amp]; ring
  have:=𝓼 (λ n ↦ 1/å n) (λ n ↦ æ (-Ý c n)) E
   (λ n _ _ ↦ by positivity)
   (λ n C _ ↦ by
    have U:(0:ℝ)<å n:=ὀ.mpr (by exact_mod_cast (show 0<n by omega))
    apply Ἴ U
    exact ϝ (by push_cast; linarith))
   F
  refine this.trans ?_
  have zc:(0:ℝ)<p:=by exact_mod_cast B
  have O:0<å p:=ὀ.mpr zc
  have cancel : 1/å p*(å p*amp) = amp := by field_simp
  exact cancel.le
 calc ∑ j∈Ó (Ī 2 N+1),‖∑ n∈(Icc 1 N).filter (λ n ↦ Ī 2 n=j),
       1/(n:ℂ)^((1/2:ℂ)+(τ^5:ℝ)*I)‖
    ≤  ∑ j∈Ó (Ī 2 N+1),amp:=đ (λ j _ ↦ Z j)
  _=_:=by rw[ķ,Ἥ,Ł]; push_cast; ring
lemma w843_truncated_zeta {K t:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K) (Y:1024 ≤ t):
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ 
   K*t^((1351:ℝ)/8200)*(Ī 2 ⌈t^2⌉₊+1)+6:=by
 have q:0<t:=by linarith
 set τ:ℝ:=t^((5:ℕ)⁻¹:ℝ) with P
 have j:τ^5=t:=ΰ q.le (by norm_num)
 have W:0<τ:=Ἆ q _
 have F:4 ≤ τ:=by
  have:(4:ℝ)^5 ≤ τ^5:=by rw[j]; norm_num; linarith
  exact (ὄ (by norm_num) W.le (by norm_num)).mp this
 set N:ℕ:=⌈t^2⌉₊ with L
 have C:t^2 ≤ N:=Ϡ _
 have M:(N:ℝ)<t^2+1:=ἳ (by positivity)
 have O:(1:ℝ) ≤ t^2:=by nlinarith
 have B:0<N:=by
  have:(0:ℝ)<N:=by linarith
  exact_mod_cast this
 have D:(0:ℝ)<N:=by exact_mod_cast B
 set s:ℂ:=(1/2:ℂ)+t *I with z
 have H:s.re=1/2:=by simp[z]
 have G:s.im=t:=by simp[z]
 have J:s∈ἓ:=⟨by rw[H]; norm_num,by rw[G]; linarith⟩
 rw[𝓡 J B]
 have A:∑ k∈Ó N,1/((k:ℂ)+1)^s=∑ n∈Icc 1 N,1/(n:ℂ)^s:=by
  rw[ ←  Ὡ,ᾅ,
   show N+1-1=N by omega]
  refine û rfl (λ k _ ↦ ?_)
  push_cast; ring_nf
 have u5:‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖ ≤ K*t^((1351:ℝ)/8200)*(Ī 2 N+1):=by
  rw[A]
  have E:s=(1/2:ℂ)+((τ^5:ℝ):ℂ)*I:=by rw[z,j]
  rw[E]
  have lim : (N:ℝ) ≤ 2*τ^10 := by
   have : (2:ℝ)*τ^10 = 2*t^2 := by rw [← j]; ring
   rw [this]; linarith
  simpa only [j] using w843_dirichlet Kpos estimate F lim
 have Q:å N ≤ 2*t:=by
  have:å N ≤ å ((2*t)^2):=ϝ (by nlinarith)
  rwa[ϰ (by linarith)] at this
 have base_le_root:t ≤ å N:=by
  have:å (t^2) ≤ å N:=ϝ C
  rwa[ϰ q.le] at this
 have yh:‖(N:ℂ)^(1-s)/(s-1)‖ ≤ 2:=by
  rw[ź,ó B]
  have S:(1-s).re=1/2:=by simp[z]; norm_num
  rw[S, ←  Ἵ]
  have Z:t ≤ ‖s-1‖:=by
   have:=ň (s-1)
   have e:(s-1).im=t:=by simp[z]
   rw[e,Ċ q] at this; exact this
  rw[ĕ (by linarith)]
  linarith
 have X:‖s*∑' k,Ŀ s (k+N)‖ ≤ 4:=by
  refine (𝓪 (by rw[H]; norm_num) B).trans ?_
  rw[H]
  have T:‖s‖ ≤ 2*t:=by
   rw[z]
   refine (Ś _ _).trans ?_
   rw[ĉ,ᾱ,ĝ,Ĺ,Ě,
    Ċ q]
   have:‖(1/2:ℂ)‖=1/2:=by norm_num
   rw[this]; linarith
  have V:(N:ℝ)^(-(1/2:ℝ)) ≤ 1/t:=by
   rw[Ἶ D.le, ←  Ἵ, ←  ώ]
   exact Ἴ q base_le_root
  calc ‖s‖*((N:ℝ)^(-(1/2:ℝ))/(1/2)) ≤ (2*t)*((1/t)/(1/2)):=by
        gcongr
   _=4:=by field_simp; ring
 calc ‖∑ k∈Ó N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
       s*∑' k,Ŀ s (k+N)‖
    ≤  ‖∑ k∈Ó N,1/((k:ℂ)+1)^s‖+‖(N:ℂ)^(1-s)/(s-1)‖+
       ‖s*∑' k,Ŀ s (k+N)‖:=by
       refine (Ũ _ _).trans ?_
       gcongr
       exact Ś _ _
  _ ≤ K*t^((1351:ℝ)/8200)*(Ī 2 N+1)+2+4:=by gcongr
  _=_:=by ring
lemma w843_zeta_log_bound {K t:ℝ} (Kpos : 1 ≤ K) (estimate : W843DyadicBound K) (D:1024 ≤ t):
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ (4*K+6)*t^((1351:ℝ)/8200)*Ñ t:=by
 have A:0<t:=by linarith
 have h:=w843_truncated_zeta Kpos estimate D
 set N:ℕ:=⌈t^2⌉₊ with E
 have F:(N:ℝ)<t^2+1:=ἳ (by positivity)
 have k:0<N:=by
  have:(0:ℝ)<N:=ἰ (by positivity) (Ϡ (t^2))
  exact_mod_cast this
 have B:(2:ℝ)/3<Ñ 2:=by
  have:=ὠ; linarith
 have q:6 ≤ Ñ t:=by
  have O:Ù 6 ≤ 1024:=by
   have:=ὣ
   have e:Ù 6=Ù 1^6:=by rw[ ←  Ο]; norm_num
   rw[e]
   calc Ù 1^6 ≤ (2.7182818286:ℝ)^6:=by gcongr
    _ ≤ 1024:=by norm_num
  rw[Ὣ A]; linarith
 have J:(Ī 2 N:ℝ)*Ñ 2 ≤ Ñ 2+2*Ñ t:=by
  have z:2^Ī 2 N ≤ N:=n6 2 k.ne'
  have H:((2:ℝ)^Ī 2 N) ≤ N:=by exact_mod_cast z
  have:=ĥ (by positivity) H
  rw[ń] at this
  have f:(N:ℝ) ≤ 2*t^2:=by nlinarith
  have:=this.trans (ĥ (by exact_mod_cast k) f)
  rw[Ļ (by norm_num) (by positivity),ń] at this
  push_cast at this; linarith
 have G:(Ī 2 N:ℝ)+1 ≤ 4*Ñ t:=by
  have L:(0:ℝ) ≤ Ī 2 N:=by positivity
  have:(Ī 2 N:ℝ) ≤ 1+3*Ñ t:=by
   by_contra j
   push Not at j
   have:(1+3*Ñ t)*Ñ 2<(Ī 2 N:ℝ)*Ñ 2:=
    sh j (by linarith)
   nlinarith
  linarith
 have p₁ : 1 ≤ t^((1351:ℝ)/8200) := Real.one_le_rpow (by linarith) (by norm_num)
 have K₀ : 0 ≤ K := by linarith
 have main₁ : 1 ≤ t^((1351:ℝ)/8200)*Ñ t :=
  one_le_mul_of_one_le_of_one_le p₁ (by linarith)
 calc
  _ ≤ K*t^((1351:ℝ)/8200)*(Ī 2 N+1)+6 := h
  _ ≤ K*t^((1351:ℝ)/8200)*(4*Ñ t)+6 := by gcongr
  _ ≤ (4*K+6)*t^((1351:ℝ)/8200)*Ñ t := by nlinarith


lemma w843_critical_33_200 (bound : ∃ K : ℝ, 1 ≤ K ∧ W843DyadicBound K) :∃ K:ℝ,1 ≤ K∧∀ t:ℝ,
  ‖Î ((1/2:ℂ)+t *I)‖ ≤ K*(|t|+3)^((33:ℝ)/200):=by
 obtain ⟨K, Kpos, estimate⟩ := bound
 have K₀ : 0 ≤ K := by linarith
 have coeff : 0 ≤ 4*K+6 := by linarith
 have J:è (λ t:ℝ ↦ Î ((1/2:ℂ)+t *I)) (ż (-1024) 1024):=by
  intro t _
  have E:(1/2:ℂ)+t *I≠1:=by
   intro h; have:=ĸ Ἲ h; simp at this
  have hc:â (λ t:ℝ ↦ (1/2:ℂ)+t *I):=by fun_prop
  exact ((𝔩 E).continuousAt.comp
   (f:=λ t:ℝ ↦ (1/2:ℂ)+t *I) hc.continuousAt).continuousWithinAt
 obtain ⟨k,L⟩:=isCompact_Icc.exists_bound_of_continuousOn J
 have z:∀ t:ℝ,1024 ≤ t → ‖Î ((1/2:ℂ)+t *I)‖ ≤ 
   (4100*(4*K+6))*(|t|+3)^((33:ℝ)/200):=by
  intro t D
  have B:0<t:=by linarith
  have h:=w843_zeta_log_bound Kpos estimate D
  have N:Ñ t ≤ 4100*t^((1:ℝ)/4100):=by
   have:=np B.le (show (0:ℝ)<1/4100 by norm_num)
   linarith[show t^((1:ℝ)/4100)/(1/4100)=4100*t^((1:ℝ)/4100) by ring]
  have F:t^((1351:ℝ)/8200)*t^((1:ℝ)/4100)=t^((33:ℝ)/200):=by
   rw[ ←  œ B]; norm_num
  have P:t^((33:ℝ)/200) ≤ (|t|+3)^((33:ℝ)/200):=by
   apply ϲ B.le _ (by norm_num)
   rw[Ċ B]; linarith
  have M:0 ≤ t^((1351:ℝ)/8200):=by positivity
  calc ‖Î ((1/2:ℂ)+t *I)‖ ≤ (4*K+6)*t^((1351:ℝ)/8200)*Ñ t:=h
   _ ≤ (4*K+6)*t^((1351:ℝ)/8200)*(4100*t^((1:ℝ)/4100)):=by gcongr
   _=(4100*(4*K+6))*t^((33:ℝ)/200):=by rw[ ←  F]; ring
   _ ≤ _:=by gcongr
 refine ⟨max (4100*(4*K+6)) (max k 1),by simp,λ t ↦ ?_⟩
 have Q:(1:ℝ) ≤ (|t|+3)^((33:ℝ)/200):=
  Ἠ (by linarith[Ŕ t]) (by norm_num)
 have H:((4100*(4*K+6)):ℝ) ≤ max (4100*(4*K+6)) (max k 1):=ğ _ _
 rcases ų t (-1024) with D | D
 ·have hc:(1/2:ℂ)+t *I=(Ø ℂ) ((1/2:ℂ)+((-t:ℝ):ℂ)*I):=by
   apply Ὥ <;> simp
  rw[hc,riemannZeta_conj,Ἂ]
  have:=z (-t) (by linarith)
  rw[ſ] at this
  calc _ ≤ (4100*(4*K+6))*(|t|+3)^((33:ℝ)/200):=this
   _ ≤ _:=by gcongr
 rcases ų t 1024 with q | q
 ·have G:=L t ⟨D.le,q⟩
  have:k ≤ max (4100*(4*K+6)) (max k 1):=le_max_of_le_right (ğ _ _)
  calc _ ≤ k:=G
   _ ≤ max (4100*(4*K+6)) (max k 1):=this
   _=max (4100*(4*K+6)) (max k 1)*1:=(ĝ _).symm
   _ ≤ _:=by gcongr
 ·calc _ ≤ (4100*(4*K+6))*(|t|+3)^((33:ℝ)/200):=z t q.le
   _ ≤ _:=by gcongr

#print axioms w843_dirichlet
#print axioms w843_truncated_zeta
#print axioms w843_zeta_log_bound
#print axioms w843_critical_33_200

end É
end
