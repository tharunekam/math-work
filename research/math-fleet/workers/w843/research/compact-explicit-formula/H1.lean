import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
import Mathlib

-- Credit: @tharunekam

/-!
# The truncated explicit formula for Chebyshev's psi function

Source: @carterleffen's canonical Erdős 687 explicit-formula proof, Git blob
1ed0f3d4a093f1457941130b286ca4496f2b0c12. These are the original analytic-order
and Perron-contour arguments, with their original declarations and notation.
The density and Vinogradov estimates for the complete prime-gap proof are separate.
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
namespace Å
open Complex Set Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
lemma ada (x:ℝ):0 ≤ 3+4*Ő x+Ő (2*x):=by
 rw[Real.cos_two_mul]; nlinarith[ĩ (1+Ő x)]
lemma wk {n:ℕ} (q:n≠0) (σ γ:ℝ):
  (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re=
   Λ n*Ù (-σ*Ñ n)*Ő (γ*Ñ n):=by
 rw[rj q]
 have B:(n:ℂ)≠0:=by exact_mod_cast q
 rw[ᾃ, ←  cpow_neg,cpow_def_of_ne_zero B]
 have A:Complex.log (n:ℂ)=(Ñ n:ℂ):=by
  rw[ ←  m7,ῗ (Ĝ n)]
 rw[A]
 have e:(Ñ n:ℂ)*-((σ:ℂ)+γ*I)=
   ((-σ*Ñ n:ℝ):ℂ)+((-(γ*Ñ n):ℝ):ℂ)*I:=by push_cast; ring
 rw[e,Complex.exp_add_mul_I, ←  ou, ←  Ť, ←  ť]
 simp only[mul_re,ð,ā,add_re,I_re,I_im,mul_im,add_im]
 rw[Real.cos_neg]
 ring
lemma zk {s:ℂ} (f:1<s.re):ä (ũ (λ n:ℕ ↦ (Λ n:ℂ)) s):=
 ArithmeticFunction.LSeriesSummable_vonMangoldt f
lemma ahk {σ γ:ℝ} (hσ:1<σ):
  0 ≤ 3*(-Ô Î (σ:ℂ)).re+
   4*(-Ô Î ((σ:ℂ)+γ*I)).re+
   (-Ô Î ((σ:ℂ)+((2*γ:ℝ):ℂ)*I)).re:=by
 have H:∀ γ':ℝ,-Ô Î ((σ:ℂ)+γ'*I)=
   ý (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ'*I):=by
  intro γ'
  have D:1<((σ:ℂ)+γ'*I).re:=by simp; exact hσ
  rw[ka D,Ὑ,
   ᾧ]
 have K:=H 0
 simp only[ofReal_zero,þ,ŵ] at K
 rw[K,H γ,H (2*γ)]
 have D:∀ γ':ℝ,1<((σ:ℂ)+γ'*I).re:=λ γ' ↦ by simp; exact hσ
 have P:1<(σ:ℂ).re:=by simp; exact hσ
 have j:=zk P
 have C:=zk (D γ)
 have B:=zk (D (2*γ))
 unfold ý
 rw[qk j,qk C,qk B,
   ←  𝕮, ←  𝕮]
 have sa:ä λ n ↦ 3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re:=by
  simpa using (rl.summable j).mul_left 3
 have J:ä λ n ↦ 4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re:=by
  simpa using (rl.summable C).mul_left 4
 have Q:ä λ n ↦ (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by
  simpa using (rl.summable B)
 have e:∑' n,(3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re+
   4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re+
   (ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re)=
   ∑' n,3*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re+
   ∑' n,4*(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re+
   ∑' n,(ũ (λ n:ℕ ↦ (Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by
  rw[(sa.add J).tsum_add Q,sa.tsum_add J]
 rw[ ←  e]
 apply tsum_nonneg
 intro n
 rcases eq_or_ne n 0 with rfl | G
 ·simp
 have E:(ũ (λ n:ℕ ↦ (Λ n:ℂ)) (σ:ℂ) n).re=Λ n*Ù (-σ*Ñ n):=by
  have:=wk G σ 0
  simp only[ofReal_zero,þ,ŵ,Real.cos_zero,ĝ] at this
  exact this
 rw[E,wk G,wk G]
 have hΛ:0 ≤ Λ n:=ArithmeticFunction.vonMangoldt_nonneg
 have N:0<Ù (-σ*Ñ n):=ĳ _
 have O:=ada (γ*Ñ n)
 rw[show 2*γ*Ñ n=2*(γ*Ñ n) by ring]
 have:0 ≤ Λ n*Ù (-σ*Ñ n):=Ģ hΛ N.le
 nlinarith
lemma z4:∃ xg > 0,∃ abe:ℝ,∀ η:ℝ,0<η → η<xg → 
  (-Ô Î ((1+η:ℝ):ℂ)).re ≤ 1/η+abe:=by
 obtain ⟨C,B⟩:=log_deriv_riemannZeta_add_inv_sub_bounded.bound
 rw[eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at B
 obtain ⟨ε,hε,A⟩:=B
 refine ⟨ε,hε,C,λ η hη q ↦ ?_⟩
 set s:ℂ:=((1+η:ℝ):ℂ) with k
 have G:s≠1:=by
  intro h; have:=ĸ re h; simp[k] at this; linarith
 have E:dist s 1<ε:=by
  rw[Ņ,k]
  have:((1+η:ℝ):ℂ)-1=(η:ℂ):=by push_cast; ring
  rw[this,Ĺ,Ě,Ċ hη]; exact q
 have F:=A E G
 simp only[Č,ĝ] at F
 set X:ℂ:=deriv Î s/Î s+(s-1)⁻¹ with D
 have j:(s-1)⁻¹=((1/η:ℝ):ℂ):=by
  rw[k]; push_cast; ring
 have e:-Ô Î s=((1/η:ℝ):ℂ)-X:=by
  rw[Ὑ,D, ←  j]; ring
 rw[e,sub_re,ð]
 have J:=ϡ X
 have H:=neg_le_abs X.re
 linarith
lemma ux {a:ℝ} (z:0<a) (N:ℕ):
  ∑ n∈Ĵ N,(n:ℝ)^(-(1+a)) ≤ 1+1/a:=by
 have A:∀ M:ℕ,∑ n∈Ĵ (M+2),(n:ℝ)^(-(1+a)) ≤ 1+1/a:=by
  intro M
  rw[fq,fq]
  have k:∑ i∈Ĵ M,((i+1+1:ℕ):ℝ)^(-(1+a)) ≤ 
    ∫ u in (1:ℝ)..1+M,u^(-(1+a)):=by
   have:=lx (x₀:=1) (a:=M) (f:=λ u:ℝ ↦ u^(-(1+a)))
    (by
     intro u B v _ d
     exact Ὗ (by linarith[B.1]) d (by linarith))
   refine ī (ϐ ?_) this
   apply û rfl
   intro i _
   push_cast; ring_nf
  have G:(0:ℝ) ≤ M:=Ĝ M
  have F:∫ u in (1:ℝ)..1+M,u^(-(1+a))=((1+M)^(-a)-1)/(-a):=by
   rw[pn (Or.inr ⟨by linarith,by
    rw[Ἷ (by linarith)]; norm_num⟩)]
   rw[show -(1+a)+1=-a by ring,oi]
  have H:0 ≤ (1+(M:ℝ))^(-a):=by positivity
  have C:((1+M)^(-a)-1)/(-a) ≤ 1/a:=by
   rw[𝖇, ←  ᾧ]
   apply ř (by linarith) z.le
  have D:((0:ℕ):ℝ)^(-(1+a))=0:=by
   rw[mw]; exact qu (by linarith)
  have E:((0+1:ℕ):ℝ)^(-(1+a))=1:=by simp
  rw[D,E]
  linarith
 calc ∑ n∈Ĵ N,(n:ℝ)^(-(1+a))
    ≤  ∑ n∈Ĵ (N+2),(n:ℝ)^(-(1+a)):=
       Ŷ (jn.mpr (by omega))
        (λ _ _ _ ↦ by positivity)
  _ ≤ 1+1/a:=A N
lemma abf {s:ℂ} (E:1<s.re):(s.re-1)/s.re ≤ ‖Î s‖:=by
 have k:=qj E
 rw[rn E] at k
 have A:ä λ n:ℕ ↦ ‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=
  summable_norm_iff.mpr (mf.mpr E)
 set a:=s.re-1 with O
 have B:0<a:=by linarith
 have H:∀ n:ℕ,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖ ≤ (n:ℝ)^(-(1+a)):=by
  intro n
  rw[r4]
  split_ifs with D
  ·positivity
  ·have Q:(1:ℝ) ≤ n:=by exact_mod_cast Ὺ.mpr D
   have hμ:‖((μ n:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast 𝔧
   calc ‖((μ n:ℤ):ℂ)‖/(n:ℝ)^s.re ≤ 1/(n:ℝ)^s.re:=
         ř hμ (by positivity)
    _ = (n:ℝ)^(-(1+a)):=by
        rw[O,show -(1+(s.re-1))=-s.re by ring,Ἶ (by linarith),ώ]
 have G:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ 1+1/a:=by
  calc ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ ∑' n,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=ᾡ A
   _ ≤ ∑' n:ℕ,(n:ℝ)^(-(1+a)):=
       𝕱 H A (ᾤ.mpr (by linarith))
   _ ≤ 1+1/a:=
       lh (λ n ↦ by positivity) (ux B)
 have D:=ĸ norm k
 rw[ĉ,Č] at D
 have J:0<‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=by
  by_contra h; push Not at h
  have:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖=0:=le_antisymm h (ċ _)
  rw[this,ê] at D; exact zero_ne_one D
 have P:1+1/a=s.re/a:=by field_simp; ring
 rw[P] at G
 have K:‖Î s‖=1/‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=by
  field_simp; linarith
 rw[K,ħ (by linarith) J]
 rw[Ĥ B] at G
 nlinarith
end Å
namespace Æ
open Complex Set Filter Topology Metric
lemma 𝓻 {f:ℂ → ℂ} (hf:ç ℂ f) {ρ:ℂ} (K:Õ f ρ≠⊤):
  ∃ g:ℂ → ℂ,ç ℂ g∧g ρ≠0∧
   ∀ z,f z=(z-ρ)^(Ï f ρ)*g z:=by
 set n:=Ï f ρ with J
 have L:Õ f ρ=n:=(lk K).symm
 obtain ⟨H,a3m,B,hev⟩:=((hf.analyticAt ρ).analyticOrderAt_eq_natCast).mp L
 set g:ℂ → ℂ:=λ z ↦ if z=ρ then H ρ else f z/(z-ρ)^n with j
 refine ⟨g, ?_,by simp[j,B], ?_⟩
 ·intro z
  by_cases ñ:z=ρ
  ·subst ñ
   have:g =ᶠ[𝓝 z] H:=by
    filter_upwards[hev] with w G
    by_cases F:w=z
    ·simp[j,F]
    ·simp only[j,ã F,G,ύ]
     rw[ῢ _ (ᾄ _ (İ.mpr F))]
   exact a3m.differentiableAt.congr_of_eventuallyEq this
  ·have:g =ᶠ[𝓝 z] λ w ↦ f w/(w-ρ)^n:=by
    filter_upwards[ᾁ.mem_nhds ñ] with w G
    simp[j,show w≠ρ from G]
   refine DifferentiableAt.congr_of_eventuallyEq ?_ this
   exact (hf z).div (by fun_prop) (ᾄ _ (İ.mpr ñ))
 ·intro z
  by_cases ñ:z=ρ
  ·subst ñ
   have:=hev.self_of_nhds
   simp only[ύ] at this
   rw[this]; simp[j]
  ·simp only[j,ã ñ]
   rw[qa _ (ᾄ _ (İ.mpr ñ))]
lemma yb {f:ℂ → ℂ} (T:ç ℂ f) (N:∀ ρ,Õ f ρ≠⊤)
  (S:Finset ℂ):
  ∃ g:ℂ → ℂ,ç ℂ g∧(∀ ρ∈S,g ρ≠0)∧
   (∀ z,f z=(∏ ρ∈S,(z-ρ)^(Ï f ρ))*g z)∧
   ∀ w∉S,Õ g w=Õ f w:=by
 classical
 refine n7 S ?_ ?_
 ·exact ⟨f,T,by simp,by simp,λ _ _ ↦ rfl⟩
 ·intro a S L P
  obtain ⟨g,Q,E,H,B⟩:=P
  have k:Õ g a=Õ f a:=B a L
  obtain ⟨D,hg',G,j⟩:=𝓻 Q (by rw[k]; exact N a)
  have R:Ï g a=Ï f a:=by
   unfold Ï; rw[k]
  rw[R] at j
  refine ⟨D,hg', ?_, ?_, ?_⟩
  ·intro ρ C
   rw[Ἰ] at C
   rcases C with rfl | C
   ·exact G
   ·intro K; apply E ρ C; rw[j ρ,K,ê]
  ·intro z; rw[os L,H z,j z]; ring
  ·intro w J
   rw[Ἰ,not_or] at J
   have e:g=(λ z ↦ (z-a)^(Ï f a))*D:=funext j
   have M:Õ g w=
     Õ (λ z ↦ (z-a)^(Ï f a)) w+Õ D w:=by
    rw[e]; exact o0 (by fun_prop) (hg'.analyticAt w)
   have K:Õ (λ z ↦ (z-a)^(Ï f a)) w=0:=
    ώ.mpr (Or.inr (ᾄ _ (İ.mpr J.1)))
   rw[K,ϟ] at M
   rw[ ←  M,B w J.2]
lemma wc (ρ z:ℂ) (m:ℕ):
  Ô (λ w ↦ (w-ρ)^m) z=m/(z-ρ):=by
 rw[logDeriv_fun_pow (by fun_prop) m]
 simp[Ὑ,ᾃ]
lemma 𝓵 {f:ℂ → ℂ} (hf:ç ℂ f) (uq:∀ ρ,Õ f ρ≠⊤)
  {k:ℂ} {u:ℝ} (hu:0<u) (ai9:f k≠0) (S:Finset ℂ)
  (zl:∀ ρ∈S,ρ∈Ò k (11/5*u))
  (aaw:∀ ρ∈Ò k (11/5*u),f ρ=0 → ρ∈S)
  {M:ℝ} (hM:1 ≤ M) (R:∀ z∈sphere k (12/5*u),‖f z‖ ≤ M*‖f k‖)
  {z:ℂ} (ñ:z∈Ò k (2*u)) (zv:f z≠0):
  ‖Ô f z-∑ ρ∈S,(Ï f ρ:ℂ)/(z-ρ)‖ ≤ 
   420*(Ñ M+(∑ ρ∈S,Ï f ρ)*Ñ 11+1)/u:=by
 classical
 obtain ⟨g,hg,hgS,hfg,-⟩:=yb hf uq S
 set m:ℂ → ℕ:=λ ρ ↦ Ï f ρ with hm
 set N:ℕ:=∑ ρ∈S,m ρ with hN
 set P:ℂ → ℂ:=λ w ↦ ∏ ρ∈S,(w-ρ)^m ρ with hP
 have L:∀ w,f w=P w*g w:=hfg
 have Q:∀ w∈Ò k (11/5*u),g w≠0:=by
  intro w G h0
  by_cases X:w∈S
  ·exact hgS w X h0
  ·exact X (aaw w G (by rw[L w,h0,ê]))
 have arc:g k≠0:=Q k (ę (by positivity))
 have afa:∀ w∈sphere k (12/5*u),(u/5:ℝ)^N ≤ ‖P w‖:=by
  intro w G
  simp only[hP,ra,ἲ]
  rw[hN, ←  𝖂]
  apply 𝕳 (λ _ _ ↦ by positivity)
  intro ρ V
  apply Ĉ (by positivity)
  have Z:=zl ρ V
  rw[á,Ņ] at Z
  rw[mem_sphere,Ņ] at G
  have:=qs (w-k) (ρ-k)
  have e:(w-k)-(ρ-k)=w-ρ:=by ring
  rw[e] at this; linarith
 have ard:‖P k‖ ≤ (11/5*u:ℝ)^N:=by
  simp only[hP,ra,ἲ]
  rw[hN, ←  𝖂]
  apply 𝕳 (λ _ _ ↦ by positivity)
  intro ρ V
  apply Ĉ (ċ _)
  have Z:=zl ρ V
  rw[á,Ņ] at Z
  rw[norm_sub_rev]; exact Z
 have anh:∀ w∈Ò k (11/5*u),‖g w‖ ≤ M*‖f k‖/(u/5)^N:=by
  intro w G
  apply me (U:=ball k (12/5*u)) isBounded_ball
   hg.diffContOnCl
  ·intro v J
   rw[frontier_ball _ (by positivity)] at J
   have Y:=afa v J
   have avy:0<‖P v‖:=ἰ (by positivity) Y
   have hfv:‖f v‖=‖P v‖*‖g v‖:=by rw[L,ĉ]
   calc ‖g v‖=‖f v‖/‖P v‖:=by rw[hfv]; field_simp
    _ ≤ M*‖f k‖/(u/5)^N:=
        su (by positivity) (R v J) (by positivity) Y
  ·rw[n3 _ (by positivity)]
   exact í (by nlinarith) G
 have ajr:∀ w∈Ò k (11/5*u),‖g w‖ ≤ M*11^N*‖g k‖:=by
  intro w G
  have a3o:‖f k‖ ≤ ‖g k‖*(11/5*u)^N:=by
   rw[L,ĉ,Ŵ]
   exact î ard (ċ _)
  have hu5:0<(u/5)^N:=by positivity
  have e:(11/5*u:ℝ)^N/(u/5)^N=11^N:=by
   rw[ ←  ἀ]; congr 1; field_simp
  calc ‖g w‖ ≤ M*‖f k‖/(u/5)^N:=anh w G
   _ ≤ M*(‖g k‖*(11/5*u)^N)/(u/5)^N:=by gcongr
   _=M*‖g k‖*((11/5*u)^N/(u/5)^N):=by ring
   _=M*11^N*‖g k‖:=by rw[e]; ring
 set φ:ℂ → ℂ:=λ w ↦ deriv g w/g w with abr
 have hφ:à ℂ φ (ball k (11/5*u)):=λ w G ↦ 
  (((hg.analyticAt w).deriv.differentiableAt).div (hg w)
   (Q w (Đ G))).differentiableWithinAt
 obtain ⟨h,hh0,K⟩:=(hφ.isExactOn_ball).with_val_at k 0
 have xm:∀ w∈ball k (11/5*u),g w*ϙ (-h w)=g k:=by
  intro w G
  have yc:à ℂ (λ w ↦ g w*ϙ (-h w)) (ball k (11/5*u)):=
   λ v J ↦ ((hg v).mul ((K v J).differentiableAt.neg.cexp)).differentiableWithinAt
  have are:EqOn (deriv λ w ↦ g w*ϙ (-h w)) 0 (ball k (11/5*u)):=by
   intro v J
   have hd:ÿ (λ w ↦ g w*ϙ (-h w)) _ v:=
    (hg v).hasDerivAt.mul ((K v J).neg.cexp)
   rw[hd.deriv]
   have hgv:=Q v (Đ J)
   simp only[abr,om,ru]
   field_simp
   ring
  have:=(isOpen_ball).is_const_of_deriv_eq_zero (convex_ball k _).isPreconnected yc are
   G (mem_ball_self (by positivity))
  rw[this,hh0,𝕶,m1,ĝ]
 have tu:∀ w∈ball k (11/5*u),(h w).re ≤ Ñ M+N*Ñ 11:=by
  intro w G
  have hgw:g w=g k*ϙ (h w):=by
   rw[ ←  xm w G,ϋ, ←  ῐ,neg_add_cancel,m1,ĝ]
  have hn:‖g w‖=‖g k‖*Ù (h w).re:=by rw[hgw,ĉ,p5]
  have hr:=ajr w (Đ G)
  rw[hn] at hr
  have ani:0<‖g k‖:=Ἧ.mpr arc
  have hle:Ù (h w).re ≤ M*11^N:=by
   have:=hr; rw[Ŵ (M*11^N)] at this
   exact lg this ani
  have tj:0<M*11^N:=by positivity
  have:=(Ὣ tj).mpr hle
  rw[Ļ (by positivity) (by positivity),ń] at this
  exact this
 set A:ℝ:=Ñ M+N*Ñ 11+1 with ajs
 have hA:0<A:=by
  have Z:=ĵ hM
  have h2:0 ≤ (N:ℝ)*Ñ 11:=
   Ģ (Ĝ _) (ĵ (by norm_num))
  linarith
 have hBC:∀ v∈Ò k (21/10*u),‖h v‖ ≤ 42*A:=by
  intro v J
  set H:ℂ → ℂ:=λ w ↦ h (k+w) with hH
  have u3:∀ w∈ball (0:ℂ) (11/5*u),k+w∈ball k (11/5*u):=by
   intro w G
   rw[m3] at G
   rw[mem_ball,Ņ,𝕾]; exact G
  have hHd:à ℂ H (ball 0 (11/5*u)):=λ w G ↦ 
   (((K (k+w) (u3 w G)).differentiableAt).comp w
    (ū.const_add k)).differentiableWithinAt
  have wd:MapsTo H (ball 0 (11/5*u)) {z | z.re ≤ A}:=by
   intro w G
   simp only[o1,hH]
   have:=tu (k+w) (u3 w G)
   linarith
  have hH0:H 0=0:=by simp[hH,hh0]
  rw[á,Ņ] at J
  have G:v-k∈ball (0:ℂ) (11/5*u):=by
   rw[m3]; nlinarith
  have hb:=pg hA hHd wd (by positivity) G hH0
  simp only[hH,add_sub_cancel] at hb
  refine hb.trans ?_
  have xo:0<11/5*u-‖v-k‖:=by nlinarith
  rw[ĕ xo]
  nlinarith[ċ (v-k)]
 have ado:z∈ball k (11/5*u):=by
  rw[á] at ñ; rw[mem_ball]; nlinarith
 have ahl:‖deriv h z‖ ≤ 42*A/(u/10):=by
  apply gu (by positivity)
  ·apply i2
   rw[n3 _ (by positivity)]
   intro v J
   apply (K v ?_).differentiableAt.differentiableWithinAt
   rw[á] at J ñ; rw[mem_ball]
   nlinarith[pq v z k]
  ·intro v J
   apply hBC
   rw[mem_sphere] at J; rw[á] at ñ ⊢
   nlinarith[pq v z k]
 have hdz:deriv h z=φ z:=(K z ado).deriv
 have hPz:P z≠0:=λ h0 ↦ zv (by rw[L,h0,þ])
 have hgz:g z≠0:=Q z (Đ ado)
 have hPd:ë ℂ P z:=by simp only[hP]; fun_prop
 have ur:Ô f z=Ô P z+Ô g z:=by
  rw[show f=λ w ↦ P w*g w from funext L]
  exact tf z hPz hgz hPd (hg z)
 have anj:Ô P z=∑ ρ∈S,(m ρ:ℂ)/(z-ρ):=by
  have te:∀ ρ∈S,(z-ρ)^m ρ≠0:=λ ρ V ↦ (𝕬.mp hPz) ρ V
  rw[hP,sj (f:=λ ρ w ↦ (w-ρ)^m ρ) te (λ ρ _ ↦ by fun_prop)]
  exact û rfl (λ ρ _ ↦ wc ρ z (m ρ))
 have ajt:Ô f z-∑ ρ∈S,(Ï f ρ:ℂ)/(z-ρ)=deriv h z:=by
  rw[hdz,ur,anj]
  simp only[hm,abr,Ὑ]
  ring
 rw[ajt]
 calc ‖deriv h z‖ ≤ 42*A/(u/10):=ahl
  _ = 420*(Ñ M+(∑ ρ∈S,Ï f ρ)*Ñ 11+1)/u:=by
      rw[ajs,hN]; push_cast; field_simp; ring
end Æ
namespace Ç
open Complex Set Filter Topology Metric Å Æ
def ᾶ (α A vd:ℝ):Prop:=
 ∀ s:ℂ,vd ≤ |s.im| → 1-Ñ |s.im|^(-α) ≤ s.re → s.re ≤ 3 → 
  ‖Î s‖ ≤ Ñ |s.im|^A
def Ų:Prop:=∀ K:ℝ,∃ afb:ℝ,∀ ρ:ℂ,Î ρ=0 → 0<ρ.re → afb ≤ |ρ.im| → 
    ρ.re ≤ 1-K*Ñ (Ñ |ρ.im|)/Ñ |ρ.im|
lemma ŕ {s:ℂ} (d:s≠1):Ð s=(s-1)*Î s:=by
 rw[mg d, ←  ϋ,mul_inv_cancel₀ (İ.mpr d),Œ]
lemma ᾷ (ρ:ℂ):Õ Ð ρ≠⊤:=by
 have hA:õ ℂ Ð univ:=λ z _ ↦ Ξ.analyticAt z
 have j:Ð 2≠0:=by
  rw[ŕ (by norm_num)]
  exact ὤ (by norm_num) (p7 (by norm_num))
 have g:Õ Ð 2=0:=ώ.mpr (Or.inr j)
 exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ ρ)
  (by rw[g]; exact ENat.zero_ne_top)
lemma 𝔀 {f:ℂ → ℂ} (hf:ç ℂ f) {U:Set ℂ} {ρ:ℂ} (x:ρ∈U):
  ş f U ρ=(Ï f ρ:ℤ):=by
 have hA:AnalyticAt ℂ f ρ:=hf.analyticAt ρ
 have j:MeromorphicOn f U:=λ z _ ↦ (hf.analyticAt z).meromorphicAt
 rw[qh j x,hA.meromorphicOrderAt_eq]
 unfold Ï
 generalize Õ f ρ=k
 induction k using 𝖀 <;> simp
lemma aju {f:ℂ → ℂ} (hf:ç ℂ f) {ρ:ℂ} (B:Õ f ρ≠⊤)
  (z:f ρ=0):1 ≤ Ï f ρ:=by
 have C:Õ f ρ≠0:=by
  intro h
  rw[ώ] at h
  rcases h with h | h
  ·exact h (hf.analyticAt ρ)
  ·exact h z
 by_contra d
 push Not at d
 have:Ï f ρ=0:=by omega
 apply C
 rw[ ←  lk B,this]; rfl
lemma zm:Ñ 11<5/2:=by
 rw[m6 (by norm_num)]
 have d:=ᾢ
 have f:(3/2:ℝ) ≤ Ù (1/2):=by linarith[ϓ (1/2:ℝ)]
 have:Ù (5/2)=Ù 1*Ù 1*Ù (1/2):=by
  rw[ ←  Į, ←  Į]; norm_num
 rw[this]
 have:(2.7182818283:ℝ)*2.7182818283*(3/2) ≤ Ù 1*Ù 1*Ù (1/2):=by
  apply Ď _ f (by norm_num) (by positivity)
  exact Ď d.le d.le (by norm_num) (by positivity)
 linarith
lemma 𝓯 {t η u B:ℝ} (ht:4 ≤ |t|) (hη:0<η) (ank:η ≤ 1) (hu:0<u)
  (x8:u ≤ 1/3) (hB:1 ≤ B)
  (hbd:∀ z∈sphere (((1+η:ℝ):ℂ)+t *I) (12/5*u),‖Î z‖ ≤ B):
  (-Ô Î (((1+η:ℝ):ℂ)+t *I)).re ≤ 
    1+13100*(Ñ (4*B/η)+1)/u∧
   ∀ ρ,Î ρ=0 → ρ∈Ò (((1+η:ℝ):ℂ)+t *I) (11/5*u) → 
    (-Ô Î (((1+η:ℝ):ℂ)+t *I)).re ≤ 
     1+13100*(Ñ (4*B/η)+1)/u-(1/((((1+η:ℝ):ℂ)+t *I)-ρ)).re:=by
 classical
 set E:ℂ:=((1+η:ℝ):ℂ)+t *I with ai9
 have Q:E.re=1+η:=by simp[ai9]
 have T:E.im=t:=by simp[ai9]
 have t8:0< |t|:=by linarith
 have xp:∀ w:ℂ,‖w-E‖ ≤ 12/5*u → w≠1:=by
  intro w P h
  rw[h] at P
  have Y:|(1-E).im| ≤ ‖1-E‖:=ň _
  have V:(1-E).im=-t:=by rw[sub_im,one_im,T,zero_sub]
  rw[V,ſ] at Y
  linarith
 have K:E≠1:=xp E (by rw[Α,Ἇ]; linarith)
 have auh:Î E≠0:=p7 (by rw[Q]; linarith)
 have zv:Ð E≠0:=by
  rw[ŕ K]; exact ὤ (İ.mpr K) auh
 have aah:|t| *η/2 ≤ ‖Ð E‖:=by
  rw[ŕ K,ĉ]
  have Y:|t| ≤ ‖E-1‖:=by
   have:=ň (E-1)
   rwa[sub_im,T,one_im,Ϻ] at this
  have V:=abf (s:=E) (by rw[Q]; linarith)
  rw[Q] at V
  have h3:η/2 ≤ (1+η-1)/(1+η):=by
   rw[show 1+η-1=η by ring,ħ (by norm_num) (by linarith)]; nlinarith
  calc |t| *η/2=|t| *(η/2):=by ring
   _ ≤ ‖E-1‖*‖Î E‖:=
       Ď Y (h3.trans V) (by linarith) (ċ _)
 have hup:∀ w∈sphere E (12/5*u),‖Ð w‖ ≤ 2*|t| *B:=by
  intro w P
  have zu:‖w-E‖=12/5*u:=by rw[mem_sphere,Ņ] at P; exact P
  have hw1:w≠1:=xp w zu.le
  rw[ŕ hw1,ĉ]
  have tu:|w.re-(1+η)| ≤ 12/5*u:=by
   have:=ϡ (w-E); rwa[sub_re,Q,zu] at this
  have um:|w.im-t| ≤ 12/5*u:=by
   have:=ň (w-E); rwa[sub_im,T,zu] at this
  have hn:‖w-1‖ ≤ 2*|t|:=by
   have:=Ἣ (w-1)
   have Y:|(w-1).re| ≤ 9/5:=by
    rw[sub_re,one_re]; rw[ö] at tu ⊢; constructor <;> linarith
   have V:|(w-1).im| ≤ |t|+4/5:=by
    rw[sub_im,one_im,Ϻ]
    have:=ἕ w.im t; linarith
   linarith
  calc ‖w-1‖*‖Î w‖ ≤ (2*|t|)*B:=
        Ď hn (hbd w P) (ċ _) (by linarith)
   _=2*|t| *B:=by ring
 set M:ℝ:=4*B/η with af1
 have w6:1 ≤ M:=by rw[af1,Ĥ hη]; linarith
 have hMf:2*|t| *B ≤ M*‖Ð E‖:=by
  calc 2*|t| *B=M*(|t| *η/2):=by
        rw[af1,ῇ,eq_div_iff hη.ne']; ring
   _ ≤ M*‖Ð E‖:=î aah (by linarith)
 have H:∀ w∈sphere E (12/5*u),‖Ð w‖ ≤ M*‖Ð E‖:=
  λ w P ↦ (hup w P).trans hMf
 set Z:Set ℂ:={ρ | Î ρ=0∧ρ∈Ò E (11/5*u)} with hZ
 have azw:Z.Finite:=by
  apply ((Ü E (11/5*u)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,G⟩
  exact ⟨G,h0⟩
 set S:=azw.toFinset with hS
 have aie:∀ ρ∈Ò E (11/5*u),ρ≠1:=by
  intro ρ G; apply xp; rw[á,Ņ] at G; linarith
 have zl:∀ ρ∈S,ρ∈Ò E (11/5*u):=by
  intro ρ G; rw[hS,Ğ] at G; exact G.2
 have av6:∀ ρ∈S,Î ρ=0:=by
  intro ρ G; rw[hS,Ğ] at G; exact G.1
 have aaw:∀ ρ∈Ò E (11/5*u),Ð ρ=0 → ρ∈S:=by
  intro ρ G h0
  have yd:=aie ρ G
  rw[ŕ yd] at h0
  rw[hS,Ğ]
  exact ⟨(𝔬.mp h0).resolve_left (İ.mpr yd),G⟩
 have hS1:∀ ρ∈S,Ð ρ=0:=by
  intro ρ G; rw[ŕ (aie ρ (zl ρ G)),av6 ρ G,ê]
 have U:(0:ℝ)<11/5*u:=by linarith
 have h12:(0:ℝ)<12/5*u:=by linarith
 have a3p:1 ≤ M*‖Ð E‖:=by
  refine ī ?_ hMf
  nlinarith[Ď ht hB (by norm_num) (Ŕ t)]
 have hJ:=p8 (c:=E) (r:=11/5*u) (R:=12/5*u)
  (f:=Ð) (by rw[Ċ U]; exact U)
  (by rw[Ċ U,Ċ h12]; linarith) a3p
  (λ z _ ↦ Ξ.analyticAt z) zv
  (by rw[Ċ h12]; exact H)
 rw[Ċ U] at hJ
 have anl:0<‖Ð E‖:=Ἧ.mpr zv
 have hRr:12/5*u/(11/5*u)=12/11:=by
  rw[mul_div_mul_right _ _ hu.ne']; norm_num
 rw[mul_div_cancel_right₀ M anl.ne',hRr] at hJ
 have xh:𝔯 (ş Ð (Ò E (11/5*u)))
   ⊆ ↑S:=by
  intro w P
  have hwB:w∈Ò E (11/5*u):=
   (ş Ð _).supportWithinDomain P
  rw[ŉ]
  apply aaw w hwB
  by_contra ñ
  apply P
  rw[𝔀 Ξ hwB]
  have:Õ Ð w=0:=ώ.mpr (Or.inr ñ)
  simp[Ï,this]
 rw[k7 _ xh] at hJ
 push_cast at hJ
 have hlM:0 ≤ Ñ M:=ĵ w6
 have hN:((∑ ρ∈S,Ï Ð ρ:ℕ):ℝ) ≤ 12*Ñ M:=by
  have e:((∑ ρ∈S,Ï Ð ρ:ℕ):ℝ)=
    ∑ ρ∈S,((ş Ð (Ò E (11/5*u)) ρ:ℤ):ℝ):=by
   push_cast
   apply û rfl
   intro ρ G
   rw[𝔀 Ξ (zl ρ G)]
   norm_cast
  rw[e]
  refine hJ.trans ?_
  have ur:1/12 ≤ Ñ (12/11):=by
   have:=ἠ (show (0:ℝ)<12/11 by norm_num)
   norm_num at this ⊢; linarith
  calc Ñ M/Ñ (12/11) ≤ Ñ M/(1/12):=
        Ş hlM (by norm_num) ur
   _=12*Ñ M:=by ring
 obtain ⟨sc,hsc⟩:∃ sc:ℂ,
   sc=∑ ρ∈S,(Ï Ð ρ:ℂ)/(E-ρ):=⟨_,rfl⟩
 have hL:=𝓵 Ξ ᾷ hu zv S
  zl aaw w6 H (ę (by linarith)) zv
 rw[ ←  hsc] at hL
 have av7:‖Ô Ð E-sc‖ ≤ 13100*(Ñ M+1)/u:=by
  refine hL.trans (ř ?_ hu.le)
  have av8:=zm
  have ast:0 ≤ Ñ 11:=ĵ (by norm_num)
  have:=Ď hN av8.le ast (by linarith)
  nlinarith
 have hev:Î =ᶠ[𝓝 E] λ w ↦ Ð w/(w-1):=by
  filter_upwards[ᾁ.mem_nhds K] with w P
  have zu:w≠1:=P
  rw[ŕ zu,ῢ _ (İ.mpr zu)]
 have hld:Ô Î E=Ô Ð E-1/(E-1):=by
  rw[(oz hev).self_of_nhds,
   tg (f:=Ð) (g:=λ w ↦ w-1) E zv
    (show E-1≠0 from İ.mpr K) (Ξ E) (by fun_prop)]
  congr 1
  simp[Ὑ]
 have hinv:‖1/(E-1)‖ ≤ 1:=by
  rw[ź,Č,ō (Ἧ.mpr (İ.mpr K))]
  have:=ň (E-1)
  rw[sub_im,T,one_im,Ϻ] at this
  linarith
 have aui:sc.re=∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  rw[hsc,Complex.re_sum]
  apply û rfl
  intro ρ _
  rw[ᾮ, ←  m7,Complex.re_ofReal_mul]
 have vw:∀ ρ∈S,0 ≤ (1/(E-ρ)).re:=by
  intro ρ G
  have yd:ρ.re<1:=by
   by_contra h; push Not at h; exact ὅ h (av6 ρ G)
  rw[ώ,Complex.inv_re]
  apply Ū _ (Complex.normSq_nonneg _)
  rw[sub_re,Q]; linarith
 have u5:(-Ô Î E).re ≤ 1+13100*(Ñ M+1)/u-
   ∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  rw[hld,neg_sub,sub_re, ←  aui]
  have Y:= ot (1/(E-1))
  have V:=ϡ (Ô Ð E-sc)
  rw[ö,sub_re] at V
  linarith[V.1]
 have af3:0 ≤ ∑ ρ∈S,(Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=
  ŧ (λ ρ G ↦ Ģ (Ĝ _) (vw ρ G))
 refine ⟨by linarith, ?_⟩
 intro ρ yw ahm
 have X:ρ∈S:=by rw[hS,Ğ]; exact ⟨yw,ahm⟩
 have hm1:(1:ℝ) ≤ Ï Ð ρ:=by
  exact_mod_cast aju Ξ (ᾷ ρ)
   (hS1 ρ X)
 have a6s:=𝖆
  (f:=λ ρ ↦ (Ï Ð ρ:ℝ)*(1/(E-ρ)).re)
  (λ ρ G ↦ Ģ (Ĝ _) (vw ρ G)) X
 have Y:(1/(E-ρ)).re ≤ (Ï Ð ρ:ℝ)*(1/(E-ρ)).re:=by
  nlinarith[vw ρ X]
 linarith[u5]
lemma auj {α α' A A' vd anm:ℝ} (h:ᾶ α A vd) (hα:α ≤ α') (z:A ≤ A') (x:vd ≤ anm)
  (f:3 ≤ anm):ᾶ α' A' anm:=by
 intro s k C g
 have B:3 ≤ |s.im|:=f.trans k
 have p:1 ≤ Ñ |s.im|:=by
  have q:Ù 1 ≤ |s.im|:=by have:=ὣ; linarith
  have:=ĥ (ĳ 1) q; rwa[ᾀ] at this
 have q:Ñ |s.im|^(-α') ≤ Ñ |s.im|^(-α):=
  ĺ p (by linarith)
 calc ‖Î s‖ ≤ Ñ |s.im|^A:=h s (x.trans k) (by linarith) g
  _ ≤ Ñ |s.im|^A':=ĺ p z
lemma Ῥ {α A vd:ℝ} (q:ᾶ α A vd) (H:0 ≤ A) (hα:0 ≤ α) {T t η θ:ℝ}
  (O:vd+4 ≤ T) (K:3 ≤ vd) (F:T ≤ |t|) (J:|t| ≤ 2*T) (hη:0<η)
  (x:η ≤ θ/5) (N:θ ≤ 1) (hθ:θ ≤ (2*Ñ T)^(-α)):
  ∀ z∈sphere (((1+η:ℝ):ℂ)+t *I) (12/5*(θ/3)),
   ‖Î z‖ ≤ (2*Ñ T)^A:=by
 intro z ñ
 rw[mem_sphere,Ņ] at ñ
 have C:|z.re-(1+η)| ≤ 12/5*(θ/3):=by
  have:=ϡ (z-(((1+η:ℝ):ℂ)+t *I))
  rw[ñ] at this
  have e:(z-(((1+η:ℝ):ℂ)+t *I)).re=z.re-(1+η):=by simp
  rwa[e] at this
 have P:|z.im-t| ≤ 12/5*(θ/3):=by
  have:=ň (z-(((1+η:ℝ):ℂ)+t *I))
  rw[ñ] at this
  have e:(z-(((1+η:ℝ):ℂ)+t *I)).im=z.im-t:=by simp
  rwa[e] at this
 have M:0 ≤ θ:=by linarith
 rw[ö] at C
 have L:T-1 ≤ |z.im|:=by
  have:=ἕ t z.im; rw[ὂ] at this; linarith
 have D:|z.im| ≤ 2*T+1:=by
  have:=ἕ z.im t; linarith
 have Q:0<T:=by linarith
 have g:0<Ñ |z.im|:=ϑ (by linarith)
 have k:Ñ |z.im| ≤ 2*Ñ T:=by
  calc Ñ |z.im| ≤ Ñ (T^2):=ĥ (by linarith) (by nlinarith)
   _=2*Ñ T:=by rw[ń]; norm_num
 have E:θ ≤ Ñ |z.im|^(-α):=
  hθ.trans (Ὗ g k (by linarith))
 calc ‖Î z‖ ≤ Ñ |z.im|^A:=q z (by linarith) (by linarith) (by linarith)
  _ ≤ (2*Ñ T)^A:=ϲ g.le k H
lemma ari {α A vd:ℝ} (hGB:ᾶ α A vd) (bdn:1/2 ≤ α) (bdo:α<1) (hA:0 ≤ A)
  (af6:3 ≤ vd):Ų:=by
 obtain ⟨xg,ajv,F,azx⟩:=z4
 intro K
 obtain ⟨c,ajw⟩:∃ c:ℝ,c=2000000*(A+4):=⟨_,rfl⟩
 have t9:0<c:=by rw[ajw]; linarith
 have hc5:5 ≤ c:=by rw[ajw]; linarith
 obtain ⟨Z,al8⟩:∃ Z:ℝ,Z=max K 0:=⟨_,rfl⟩
 have a3q:K ≤ Z:=by rw[al8]; exact ğ _ _
 have bdp:0 ≤ Z:=by rw[al8]; exact ļ _ _
 obtain ⟨ε,al9⟩:∃ ε:ℝ,ε=1-α:=⟨_,rfl⟩
 have hε:0<ε:=by rw[al9]; linarith
 obtain ⟨X₀,ann⟩:∃ X₀:ℝ,X₀=max (max 1 (4*(3*|F|+5))) (2/xg):=⟨_,rfl⟩
 have hX1:1 ≤ X₀:=by rw[ann]; exact ī (ğ _ _) (ğ _ _)
 have hX2:4*(3*|F|+5) ≤ X₀:=by rw[ann]; exact ī (ļ _ _) (ğ _ _)
 have hX3:2/xg ≤ X₀:=by rw[ann]; exact ļ _ _
 have e1:∀ᶠ L:ℝ in Ć,X₀ ≤ Ñ L:=rm.eventually_ge_atTop X₀
 have e2:∀ᶠ L:ℝ in Ć,c*Ñ L ≤ L^(1/2:ℝ):=by
  have h:=(m4 (r:=1/2) (by norm_num)).bound (uc.mpr t9)
  filter_upwards[h,Ę (1:ℝ)] with L hL W
  rw[Ě,Ě,ġ (ĵ W),
   ġ (Ἀ (by linarith) _)] at hL
  calc c*Ñ L ≤ c*(1/c*L^(1/2:ℝ)):=î hL t9.le
   _=L^(1/2:ℝ):=by rw[ ←  ϋ,ῄ t9.ne',Œ]
 have e3:∀ᶠ L:ℝ in Ć,14*c*Z*Ñ L^2 ≤ L^ε:=by
  obtain ⟨d,hd⟩:∃ d:ℝ,d=14*c*Z:=⟨_,rfl⟩
  have hd0:0 ≤ d:=by rw[hd]; positivity
  have h:=(m4 (r:=ε/2) (by linarith)).bound
   (uc.mpr (show (0:ℝ)<d+1 by linarith))
  filter_upwards[h,Ę (1:ℝ)] with L hL W
  rw[Ě,Ě,ġ (ĵ W),
   ġ (Ἀ (by linarith) _)] at hL
  have vc:0<L:=by linarith
  have hpow:(L^(ε/2))^2=L^ε:=by
   rw[ ←  ϊ, ←  Ε vc.le]; congr 1; push_cast; ring
  have aax:=ĵ W
  have h2:Ñ L^2 ≤ (1/(d+1))^2*L^ε:=by
   rw[ ←  hpow, ←  ŝ]; exact Ĉ aax hL 2
  rw[ ←  hd]
  have a3r:0 ≤ L^ε:=Ἀ vc.le _
  have hdd:d*(1/(d+1))^2 ≤ 1:=by
   rw[ἀ,ᾞ,ᾥ,ō (by positivity)]; nlinarith
  calc d*Ñ L^2 ≤ d*((1/(d+1))^2*L^ε):=î h2 hd0
   _=(d*(1/(d+1))^2)*L^ε:=by ring
   _ ≤ 1*L^ε:=ą hdd a3r
   _=L^ε:=Œ _
 obtain ⟨L₁,azy⟩:=eventually_atTop.mp (e1.and (e2.and e3))
 refine ⟨max (vd+4) (Ù L₁),λ ρ yw bcf hT ↦ ?_⟩
 have bdq:ρ.re<1:=by
  by_contra h; push Not at h; exact ὅ h yw
 obtain ⟨T,H⟩:∃ T,T=|ρ.im|:=⟨_,rfl⟩
 rw[ ←  H] at hT ⊢
 have hT4:vd+4 ≤ T:=(ğ _ _).trans hT
 have hTe:Ù L₁ ≤ T:=(ļ _ _).trans hT
 have ua:0<T:=by linarith
 obtain ⟨L,O⟩:∃ L,L=Ñ T:=⟨_,rfl⟩
 rw[ ←  O]
 have awb:L₁ ≤ L:=by
  rw[O]; have:=ĥ (ĳ _) hTe; rwa[ᾀ] at this
 obtain ⟨hX,hc2,hc3⟩:=azy L awb
 obtain ⟨D,afc⟩:∃ D,D=Ñ L:=⟨_,rfl⟩
 rw[ ←  afc] at hX hc2 hc3 ⊢
 have ano:1 ≤ D:=hX1.trans hX
 have Q:0<L:=by rw[O]; exact ϑ (by linarith)
 have hLe:Ù 1 ≤ L:=by
  rw[ ←  ϛ Q, ←  afc]; exact Ŏ.mpr ano
 have hL2:2 ≤ L:=by have:=ᾢ; linarith
 have h2L:1 ≤ 2*L:=by linarith
 have S:0<2*L:=by linarith
 obtain ⟨θ,M⟩:∃ θ:ℝ,θ=(2*L)^(-α):=⟨_,rfl⟩
 have P:0<θ:=by rw[M]; exact Ἆ S _
 have zj:θ ≤ 1:=by rw[M]; exact Ῡ h2L (by linarith)
 have awd:1/(2*L) ≤ θ:=by
  rw[M,ώ, ←  o2]
  exact ĺ h2L (by linarith)
 have ajx:θ=(2:ℝ)^(-α)*L^(-α):=by
  rw[M,Ϝ (by norm_num) Q.le]
 have h2a:(2:ℝ)^(-α) ≤ 1:=Ῡ (by norm_num) (by linarith)
 have h2b:(1/2:ℝ) ≤ (2:ℝ)^(-α):=by
  rw[show (1/2:ℝ)=(2:ℝ)^(-1:ℝ) by rw[o2]; norm_num]
  exact ĺ (by norm_num) (by linarith)
 have hLa:L^(-α) ≤ L^(-(1/2:ℝ)):=
  ĺ (by linarith) (by linarith)
 have awe:0<L^(-α):=Ἆ Q _
 have auk:c*D*θ ≤ 1:=by
  have Y:θ ≤ L^(-(1/2:ℝ)):=by
   rw[ajx]
   calc (2:ℝ)^(-α)*L^(-α) ≤ 1*L^(-α):=ą h2a awe.le
    _=L^(-α):=Œ _
    _ ≤ L^(-(1/2:ℝ)):=hLa
  have h2:L^(1/2:ℝ)*L^(-(1/2:ℝ))=1:=by
   rw[ ←  œ Q]; norm_num
  calc c*D*θ ≤ L^(1/2:ℝ)*L^(-(1/2:ℝ)):=
        Ď hc2 Y P.le (Ἀ Q.le _)
   _=1:=h2
 have V:0<c*D:=Ŭ t9 (by linarith)
 obtain ⟨η,J⟩:∃ η:ℝ,η=θ/(c*D):=⟨_,rfl⟩
 have U:0<η:=by rw[J]; exact Ἅ P V
 have awf:θ^2 ≤ η:=by
  rw[J,Ĥ V]
  linarith[î auk P.le]
 have apr:η ≤ θ/5:=by
  rw[J]
  exact Ş P.le (by norm_num)
   (by linarith[Ď hc5 ano (by norm_num) t9.le])
 have aps:η ≤ 1/D:=by
  rw[J,ħ V (by linarith)]
  linarith[ą zj (by linarith:(0:ℝ) ≤ D),
   ą (by linarith:(1:ℝ) ≤ c) (by linarith:(0:ℝ) ≤ D)]
 have ank:η ≤ 1:=aps.trans (by rw[ō (by linarith)]; exact ano)
 have arj:η<xg:=by
  have Y:2 ≤ D*xg:=by have:=hX3.trans hX; rwa[ĕ ajv] at this
  have h2:1/D ≤ xg/2:=by rw[ħ (by linarith) (by norm_num)]; linarith
  linarith
 have bdr:η*(3*|F|+5) ≤ 1/4:=by
  have h4:4*(3*|F|+5) ≤ D:=hX2.trans hX
  calc η*(3*|F|+5) ≤ (1/D)*(3*|F|+5):=
        ą aps (by positivity)
   _ ≤ 1/4:=by rw[ῇ,Œ,ĕ (by linarith)]; linarith
 obtain ⟨B,ajy⟩:∃ B:ℝ,B=(2*L)^A:=⟨_,rfl⟩
 have hB1:1 ≤ B:=by rw[ajy]; exact Ἠ h2L hA
 have asy:θ ≤ (2*Ñ T)^(-α):=by rw[ ←  O,M]
 have asz:=Ῥ hGB hA (by linarith) (T:=T) (t:=ρ.im) (η:=η) (θ:=θ) hT4 af6
  (by rw[H]) (by rw[H]; linarith[Ŕ ρ.im]) U apr zj asy
 have as0:=Ῥ hGB hA (by linarith) (T:=T) (t:=2*ρ.im) (η:=η) (θ:=θ) hT4 af6
  (by rw[Ἦ,ἆ, ←  H]; linarith) (by rw[Ἦ,ἆ, ←  H])
  U apr zj asy
 rw[ ←  O, ←  ajy] at asz as0
 have yf:0<θ/3:=Ἅ P (by norm_num)
 have x8:θ/3 ≤ 1/3:=by linarith
 have hT7:4 ≤ |ρ.im|:=by rw[ ←  H]; linarith
 have h2T:4 ≤ |2*ρ.im|:=by rw[Ἦ,ἆ, ←  H]; linarith
 obtain ⟨hA1,awg⟩:=𝓯 hT7 U ank yf x8 hB1 asz
 obtain ⟨hA2,-⟩:=𝓯 h2T U ank yf x8 hB1 as0
 obtain ⟨E,hE⟩:∃ E:ℝ,E=13100*(Ñ (4*B/η)+1)/(θ/3):=⟨_,rfl⟩
 rw[ ←  hE] at hA1 awg hA2
 have anp:4*B/η ≤ 4*B*(2*L)^2:=by
  rw[ĕ U]
  have Y:(1/(2*L))^2 ≤ θ^2:=Ĉ (by positivity) awd 2
  have h2:(2*L)^2*(1/(2*L))^2=1:=by
   rw[ ←  ŝ,ῄ S.ne',ᾞ]
  have h3:1 ≤ (2*L)^2*η:=by
   calc (1:ℝ)=(2*L)^2*(1/(2*L))^2:=h2.symm
    _ ≤ (2*L)^2*θ^2:=î Y (by positivity)
    _ ≤ (2*L)^2*η:=î awf (by positivity)
  linarith[î h3 (show (0:ℝ) ≤ 4*B by linarith)]
 have anq:Ñ (4*B/η)+1 ≤ (2*A+8)*D:=by
  have Y:Ñ (4*B/η) ≤ Ñ (4*B*(2*L)^2):=
   ĥ (Ἅ (by linarith) U) anp
  have h2:Ñ (4*B*(2*L)^2)=
    Ñ 4+A*Ñ (2*L)+2*Ñ (2*L):=by
   rw[Ļ (Υ (by linarith:(0:ℝ)<4*B)) (ᾄ 2 S.ne'),
    Ļ (by norm_num) (Υ (by linarith:(0:ℝ)<B)),ajy,
    oj S,ń]
   push_cast; ring
  have h3:Ñ (2*L)=Ñ 2+D:=by
   rw[Ļ (by norm_num) Q.ne',afc]
  have h4:Ñ 4 ≤ 3:=by
   have:=Ϲ (show (0:ℝ)<4 by norm_num); linarith
  have h5:Ñ 2<1:=by have:=Μ; linarith
  have h6:0 ≤ Ñ 2:=ĵ (by norm_num)
  rw[h2,h3] at Y
  linarith[î h5.le hA,Ģ (by linarith:(0:ℝ) ≤ A+6)
   (by linarith:(0:ℝ) ≤ D-1)]
 have bds:E*η ≤ 1/20:=by
  have e:E*η=39300*(Ñ (4*B/η)+1)/(c*D):=by
   rw[hE,J]; field_simp; ring
  rw[e,ĕ V,ajw]
  linarith[Ģ (by linarith:(0:ℝ) ≤ A+4) (by linarith:(0:ℝ) ≤ D)]
 have bdt:=ahk (σ:=1+η) (γ:=ρ.im) (by linarith)
 have hX0:=azx η U arj
 have amb:(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)-ρ=((1+η-ρ.re:ℝ):ℂ):=by
  apply Ὥ <;> simp
 have anr:0<1+η-ρ.re:=by linarith
 have af9:η/7 ≤ 1-ρ.re:=by
  by_cases hin:ρ∈Ò (((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I) (11/5*(θ/3))
  ·have hb:=awg ρ yw hin
   rw[amb] at hb
   have tu:(1/((1+η-ρ.re:ℝ):ℂ)).re=1/(1+η-ρ.re):=by
    rw[ ←  Complex.ofReal_one, ←  Complex.ofReal_div,o8]
   rw[tu] at hb
   have bcg:=ὡ F
   have key:4*(1/(1+η-ρ.re)) ≤ 3*(1/η)+3*|F|+5+5*E:=by
    linarith
   have hy:(1/(1+η-ρ.re))*(1+η-ρ.re)=1:= one_div_mul_cancel anr.ne'
   have a75:η*(1/η)=1:=ῄ U.ne'
   have k2:=î key U.le
   have k3:4*η*(1/(1+η-ρ.re)) ≤ 7/2:=by linarith
   have k4:=ą k3 anr.le
   have hy':η*((1/(1+η-ρ.re))*(1+η-ρ.re))=η:=by rw[hy,ĝ]
   linarith
  ·rw[á,Ņ,not_le] at hin
   have:‖ρ-(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)‖=1+η-ρ.re:=by
    rw[ ←  Τ,neg_sub,amb,Ĺ,Ě,Ċ anr]
   rw[this] at hin
   linarith
 have bdu:L^ε/2 ≤ θ*L:=by
  rw[ajx]
  have Y:L^(-α)*L=L^ε:=by
   rw[al9,show (1-α)=-α+1 by ring,œ Q,Ϸ]
  calc L^ε/2=(1/2)*L^ε:=by ring
   _ ≤ (2:ℝ)^(-α)*L^ε:=ą h2b (Ἀ Q.le _)
   _=(2:ℝ)^(-α)*L^(-α)*L:=by rw[ϋ,Y]
 have uq:Z*D/L ≤ η/7:=by
  rw[ĕ Q,J]
  have:θ/(c*D)/7*L=θ*L/(7*c*D):=by ring
  rw[this,Ĥ (Ŭ (Ŭ (by norm_num) t9) (by linarith))]
  linarith
 have hKK:K*D/L ≤ Z*D/L:=
  ř (ą a3q (by linarith)) Q.le
 linarith
lemma apt:(∃ α<1,∃ A vd,ᾶ α A vd) → Ų:=by
 rintro ⟨α,hα,A,vd,h⟩
 exact ari (auj h (ğ α (1/2)) (ğ A 0) (ğ vd 3)
  (ļ _ _)) (ļ _ _) (max_lt hα (by norm_num)) (ļ _ _)
  (ļ _ _)
end Ç
end
section
namespace È
open Complex Real Filter Finset
def Ὄ (T:ℝ):Set ℂ:={ρ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}
lemma ἄ {ρ:ℂ} (h:Î ρ=0):ρ.re<1:=by by_contra h'; exact ὅ (not_lt.mp h') h
lemma 𝔠 (T:ℝ):(Ὄ T).Finite:=
 ((Ü (0:ℂ) (T+1)).inter_riemannZetaZeros_finite).subset λ ρ ⟨c,d,g⟩ ↦
  ⟨by rw[Ἑ,Ί]; have:=Ἣ ρ; rw[Ċ d] at this; linarith[ἄ c],c⟩
lemma acd {a b:ℝ} (q:0<a) (j:a ≤ b) {ρ:ℂ} (z:ρ≠0) (B:ρ.re ≤ 1):
  ‖((b:ℂ)^ρ-(a:ℂ)^ρ)/ρ‖ ≤ (b-a)*a^(ρ.re-1):=by
 have:=(convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ u k ↦ by simpa using (hasDerivAt_ofReal_cpow_const' (ἰ q k.1).ne' (r:=ρ-1) (by intro h; apply z; linear_combination h)).hasDerivWithinAt)
  (λ u k ↦ by rw[ῠ (ἰ q k.1)]; simpa using Ὗ q k.1 (by linarith))
  (Set.left_mem_Icc.mpr j) (Set.right_mem_Icc.mpr j)
 rw[← sub_div,Ě,ġ (by linarith)] at this; linarith
lemma alo (F:Finset ℂ) (m:ℂ → ℝ) (H:∀ ρ,0 ≤ m ρ) {x η:ℝ} (O:1 ≤ x) {J:ℕ} (K:0<J) (B:Ñ x ≤ J)
  (M:∀ ρ∈F,0 ≤ ρ.re∧ρ.re ≤ 1-η∧ρ.re<1):
  ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ Ù 1*∑ j∈(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   x^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ:=by
 classical
 have k:(0:ℝ)<J:=by exact_mod_cast K
 set A:=(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)
 set g:ℕ → ℂ → ℝ:=λ j ρ ↦ if (j:ℝ)/J ≤ ρ.re then Ù 1*(x^((j:ℝ)/J-1)*m ρ) else 0 with E
 have G:∀ j ρ,0 ≤ g j ρ:=λ j ρ ↦ by
  simp only[E]; split_ifs
  ·exact Ģ (ĳ 1).le (Ģ (by positivity) (H ρ))
  ·rfl
 have C:∀ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ j∈A,g j ρ:=λ ρ L ↦ by
  obtain ⟨S,hη,T⟩:=M ρ L
  set q:=⌊ρ.re*J⌋₊
  have N:(q:ℝ) ≤ ρ.re*J:=ὦ (by positivity)
  have Q:ρ.re*J<q+1:=ᾨ _
  have hσ:(q:ℝ)/J ≤ ρ.re:=by rw[ĕ k]; linarith
  have hσ':ρ.re-(q:ℝ)/J ≤ 1/J:=by rw[sub_le_iff_le_add,← add_div,Ĥ k]; linarith
  have D:m ρ*x^(ρ.re-1) ≤ g q ρ:=by
   simp only[E,ô hσ]
   have P:x^(ρ.re-1)=x^(ρ.re-(q:ℝ)/J)*x^((q:ℝ)/J-1):=by rw[← œ (by linarith)]; ring_nf
   have R:x^(ρ.re-(q:ℝ)/J) ≤ Ù 1:=(ĺ O hσ').trans (by rw[ἂ (by linarith),mul_one_div,Ŏ,ō k]; exact B)
   rw[P]; nlinarith[ą R (Ģ (by positivity:0 ≤ x^((q:ℝ)/J-1)) (H ρ))]
  exact D.trans (𝖆 (λ j _ ↦ G j ρ)
   (ú.mpr ⟨ŏ.mpr (by exact_mod_cast (show (q:ℝ)<J by nlinarith)),hσ.trans hη⟩))
 calc ∑ ρ∈F,m ρ*x^(ρ.re-1) ≤ ∑ ρ∈F,∑ j∈A,g j ρ:=đ C
  _=∑ j∈A,∑ ρ∈F,g j ρ:=ϱ
  _=_:=by rw[Ħ]; exact û rfl λ j _ ↦ by rw[ᾛ,Ħ,Ħ]; exact û rfl λ ρ _ ↦ by simp only[E]; split_ifs <;> ring
export Ç (Ų)
def ZD:Prop:=∃ A:ℝ,A<3∧∃ B C:ℝ,∀ σ T:ℝ,2 ≤ T →
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},(Ï Î ρ:ℝ)) ≤ C*T^(A*(1-σ))*Ñ T^B
def EF:Prop:=∃ C:ℝ,∀ x T:ℝ,2 ≤ x → 2 ≤ T → T ≤ x →
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T},
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ C*x*Ñ x^2/T
lemma 𝔞 {a b:ℝ} (z:a<b) (c:ℝ):∀ᶠ x:ℝ in Ć,c*(x^a*Ñ x^2) ≤ x^b:=by
 filter_upwards[((m4 (by linarith:0<(b-a)/2)).pow (n:=2) two_pos).bound (by positivity:0<1/(|c| +1)),eventually_gt_atTop 0] with x q j
 have k:(x^((b-a)/2))^2=x^(b-a):=by rw[← ϊ,← Ε j.le]; ring_nf
 rw[ἲ,ἲ,Ě,Ě,é,é,k] at q
 have A:|c| *Ñ x^2 ≤ x^(b-a):=(î q (Ŕ c)).trans (by rw[← ϋ,ᾥ]; have:|c| /(|c| +1) ≤ 1:=(ō (by positivity)).mpr (by linarith); nlinarith[Ἆ j (b-a)])
 rw[show x^b=x^a*x^(b-a) by rw[← œ j]; ring_nf]
 nlinarith[ą (ὡ c) (Ģ (Ἆ j a).le (ĩ (Ñ x))),Ἆ j a]
set_option maxHeartbeats 4000000 in
lemma aen (hZ:Ų) (hD:ZD) (hE:EF):
  ∀ᶠ n:ℕ in Ć,∃ p:ℕ,p.Prime∧n<p∧(p-n)^3 ≤ n^2:=by
 classical
 obtain ⟨A₀,hA₀,B₀,C₀,hCD⟩:=hD
 obtain ⟨CE₀,hCE⟩:=hE
 set A:=max A₀ 2; set B:=max B₀ 0; set M:=max C₀ 0; set V:=max CE₀ 0
 have hA2:2 ≤ A:=ļ _ _; have hA3:A<3:=max_lt hA₀ (by norm_num)
 set θ₁:=(1-1/A+2/3)/2; set δ:=1-A*(1-θ₁); set K:=(B+3)/δ
 have hδ:0<δ:=by
  have:A*(1-θ₁)=(A+3)/6:=by dsimp[θ₁]; field_simp; ring
  linarith
 have hθ₁:1/2 ≤ θ₁∧θ₁<2/3:=by
  have h1:1/A ≤ 1/2:=by rw[ħ (by linarith) two_pos]; linarith
  have h2:1/3<1/A:=by rw[div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  constructor <;> dsimp[θ₁] <;> linarith
 have ya:0 ≤ K:=Ū (by linarith[ļ B₀ 0]) hδ.le
 obtain ⟨afb,azz⟩:=hZ K
 set U:=max afb (Ù (Ù 1))
 obtain ⟨xg,ajv,aah⟩:∃ xg:ℝ,0<xg∧∀ ρ∈Ὄ U,ρ.re ≤ 1-xg:=by
  set F:=(𝔠 U).toFinset
  by_cases te:F.Nonempty
  ·obtain ⟨z,ñ,hmin⟩:=F.exists_min_image (λ ρ ↦ 1-ρ.re) te
   exact ⟨1-z.re,by linarith[ἄ ((Ğ _).mp ñ).1],λ ρ hρ ↦ by linarith[hmin ρ ((Ğ _).mpr hρ)]⟩
  ·exact ⟨1,one_pos,λ ρ hρ ↦ absurd ⟨ρ,(Ğ _).mpr hρ⟩ te⟩
 have h1:ď (λ T ↦ K*(Ñ (Ñ T)/Ñ T)) Ć (nhds 0):=by
  simpa using ((show ď (λ u ↦ Ñ u/u) Ć (nhds 0) by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp rm).const_mul K
 obtain ⟨ahp,ant⟩:=((h1.eventually (gt_mem_nhds ajv)).and (Ę U)).exists_forall_of_atTop
 have hZ':∀ T ≥ ahp,∀ ρ∈Ὄ T,ρ.re ≤ 1-K*Ñ (Ñ T)/Ñ T:=λ T hT ρ ⟨awl,tu,um⟩ ↦ by
  obtain ⟨v7,hTT⟩:=ant T hT; rw[Ὢ]
  by_cases wz:|ρ.im| ≤ U
  ·linarith[aah ρ ⟨awl,tu,wz⟩]
  ·push Not at wz
   have he:Ù (Ù 1) ≤ |ρ.im| :=(ļ _ _).trans wz.le
   have aej:Ù 1 ≤ Ñ |ρ.im| :=by rw[Ὣ (ἰ (ĳ _) he)]; exact he
   have aay:Ñ |ρ.im| ≤ Ñ T:=ĥ (ἰ (ĳ _) he) um
   have:=î (Real.log_div_self_antitoneOn (Set.mem_Ici.mpr aej) (Set.mem_Ici.mpr (aej.trans aay)) aay) ya
   have abh:=azz ρ awl tu ((ğ _ _).trans wz.le); rw[Ὢ] at abh; linarith
 have ev:=(((Ę (max 2 (Ù 1))).and
  ((tendsto_rpow_atTop (by linarith:0<(1:ℝ)-θ₁)).eventually_ge_atTop (max (max 2 ahp) (Ù (24*Ù 1*M+1))))).and
  ((𝔞 hθ₁.2 (64*V)).and (𝔞 (by norm_num:(1:ℝ)/2<2/3) 48)))
 obtain ⟨X,hX⟩:=ev.exists_forall_of_atTop
 rw[eventually_atTop]; refine ⟨max ⌈X⌉₊ 2,λ x hx ↦ ?_⟩
 have hxX:X ≤ (x:ℝ):=(Ϡ X).trans (by exact_mod_cast le_trans (le_max_left _ _) hx)
 obtain ⟨⟨hxe,anx⟩,hE3,hE4⟩:=hX (x:ℝ) hxX
 set k:ℝ:=(x:ℝ); set T:=k^(1-θ₁); set h:=k^((2:ℝ)/3)
 have a3v:2 ≤ k:=(ğ _ _).trans hxe; have Q:0<k:=by linarith
 have hT2:2 ≤ T:=((ğ _ _).trans (ğ _ _)).trans anx
 have awo:ahp ≤ T:=((ļ _ _).trans (ğ _ _)).trans anx
 have ua:0<T:=by linarith
 have hTx:T ≤ k:=(ĺ (by linarith) (by linarith:1-θ₁ ≤ 1)).trans_eq (Ϸ k)
 have hhx:h ≤ k:=(ĺ (by linarith) (by norm_num:(2:ℝ)/3 ≤ 1)).trans_eq (Ϸ k)
 have hh0:0<h:=Ἆ Q _
 have a8e:1 ≤ Ñ k:=by rw[Ὣ Q]; exact (ļ _ _).trans hxe
 have as4:24*Ù 1*M+1 ≤ Ñ T:=by rw[Ὣ ua]; exact (ļ _ _).trans anx
 have as9:0 ≤ M:=ļ _ _
 have apv:1 ≤ Ñ T:=by linarith[show 0 ≤ 24*Ù 1*M by positivity]
 have hLT:Ñ T=(1-θ₁)*Ñ k:=oj Q _
 set F:=(𝔠 T).toFinset with hF; set m:ℂ → ℝ:=λ ρ ↦ (Ï Î ρ:ℝ)
 set η:=K*Ñ (Ñ T)/Ñ T; set S:=∑ ρ∈F,m ρ*k^(ρ.re-1); set J:=⌈Ñ k⌉₊
 have a3y:(J:ℝ) ≤ 6*Ñ T:=by rw[hLT]; nlinarith[ἳ (show 0 ≤ Ñ k by linarith),show (1:ℝ)/3 ≤ 1-θ₁ by linarith]
 have hNj:∀ j∈(Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η),
   k^((j:ℝ)/J-1)*∑ ρ∈F.filter (λ ρ ↦ (j:ℝ)/J ≤ ρ.re),m ρ ≤ M*(1/Ñ T^3):=λ j hj ↦ by
  rw[ú] at hj; set σ:ℝ:=(j:ℝ)/J
  have abi:σ ≤ 1:=div_le_one_of_le₀ (by exact_mod_cast (ŏ.mp hj.1).le) (by positivity)
  have hN:=hCD σ T hT2
  have arl:{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}=↑(F.filter (λ ρ ↦ σ ≤ ρ.re)):=by
   ext ρ; simp only[o1,ῂ,hF,Ğ,Ὄ,Set.mem_ofPred_eq]; tauto
  rw[arl,th] at hN
  have hN':∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ M*(T^(A*(1-σ))*Ñ T^B):=hN.trans (by
   have hTA:T^(A₀*(1-σ)) ≤ T^(A*(1-σ)):=ĺ (by linarith) (ą (ğ _ _) (by linarith))
   have hTB:Ñ T^B₀ ≤ Ñ T^B:=ĺ apv (ğ _ _)
   calc C₀*T^(A₀*(1-σ))*Ñ T^B₀ ≤ M*T^(A₀*(1-σ))*Ñ T^B₀:=ą (ą (ğ _ _) (by positivity)) (by positivity)
    _ ≤ M*(T^(A*(1-σ))*Ñ T^B):=by rw[ϋ]; exact î (Ď hTA hTB (by positivity) (by positivity)) as9)
  have anu:k^(σ-1)*T^(A*(1-σ))*Ñ T^B ≤ 1/Ñ T^3:=by
   set L:=Ñ (Ñ T) with hL
   have vc:0 ≤ L:=ĵ apv
   have W:0<Ñ T:=by linarith
   have a3t:1/Ñ T^3=Ù (-(3*L)):=by rw[ὸ,← ϛ W,← hL,← Ο]; push_cast; rw[ώ]
   rw[ἂ Q,ἂ ua,ἂ W,← hL,← Į,← Į,a3t,Ŏ]
   have h1:K*L ≤ (1-σ)*Ñ T:=by
    have:K*L/Ñ T ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith
    rwa[ĕ W] at this
   have h2:0 ≤ 1-σ:=by have:=hj.2; dsimp only[η] at this; rw[← hL] at this; linarith[Ū (Ģ ya vc) W.le]
   have h3:Ñ T ≤ Ñ k:=by rw[hLT]; nlinarith
   have h5:δ*(K*L) ≤ δ*((1-σ)*Ñ k):=î (h1.trans (î h3 h2)) hδ.le
   have h6:δ*K=B+3:=by dsimp[K]; field_simp
   rw[hLT] at *; nlinarith
  calc k^(σ-1)*∑ ρ∈F.filter (λ ρ ↦ σ ≤ ρ.re),m ρ ≤ k^(σ-1)*(M*(T^(A*(1-σ))*Ñ T^B)):=î hN' (by positivity)
   _=M*(k^(σ-1)*T^(A*(1-σ))*Ñ T^B):=by ring
   _ ≤ M*(1/Ñ T^3):=î anu as9
 have bdx:S ≤ 1/4:=by
  have hsum:=đ hNj; rw[ķ,Ł] at hsum
  have awp:(((Ó J).filter (λ j:ℕ ↦ (j:ℝ)/J ≤ 1-η)).card:ℝ) ≤ J:=by exact_mod_cast (nh _ _).trans (by simp)
  have hS1:S ≤ Ù 1*((J:ℝ)*(M*(1/Ñ T^3))):=
   (alo F m (λ _ ↦ Ĝ _) (by linarith) (Nat.ceil_pos.mpr (by linarith)) (Ϡ _)
    (λ ρ s8 ↦ let a:=(Ğ _).mp s8; ⟨a.2.1.le,hZ' T awo ρ a,ἄ a.1⟩)).trans
   (î (hsum.trans (ą awp (by positivity))) (ĳ 1).le)
  have hS2:Ù 1*((J:ℝ)*(M*(1/Ñ T^3))) ≤ 6*Ù 1*M/Ñ T^2:=
   (î (ą a3y (by positivity)) (ĳ 1).le).trans (ϐ (by field_simp))
  have:6*Ù 1*M/Ñ T^2 ≤ 1/4:=by rw[ĕ (by positivity)]; nlinarith[ĳ 1]
  linarith
 set Z:ℝ → ℂ:=λ y ↦ ∑ ρ∈F,(Ï Î ρ:ℂ)*(y:ℂ)^ρ/ρ
 have hEF:∀ y:ℝ,2 ≤ y → T ≤ y → ‖((Ö y:ℝ):ℂ)-(y:ℂ)+Z y‖ ≤ V*y*Ñ y^2/T:=λ y hy hTy ↦ by
  have:=hCE y T hy hT2 hTy
  rw[show {ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}=↑F by rw[rf]; rfl,th] at this
  exact this.trans (ř (ą (ą (ğ _ _) (by linarith)) (ĩ _)) ua.le)
 have awr:‖Z (k+h)-Z k‖ ≤ h*S:=by
  dsimp[Z]; rw[← Ἡ,Ħ]
  refine (ŀ _ _).trans (đ λ ρ s8 ↦ ?_)
  have a:=(Ğ _).mp s8
  have hb:=acd Q (by linarith:k ≤ k+h) (λ h0 ↦ by simp[h0] at a; exact lt_irrefl _ a.2.1) (ἄ a.1).le
  rw[show (Ï Î ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ-(Ï Î ρ:ℂ)*(k:ℂ)^ρ/ρ=
   (Ï Î ρ:ℂ)*((((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ) by ring,ĉ,ὴ]
  simp only[𝕾] at hb
  calc (m ρ)*‖(((k+h:ℝ):ℂ)^ρ-(k:ℂ)^ρ)/ρ‖ ≤ m ρ*(h*k^(ρ.re-1)):=î hb (Ĝ _)
   _=h*(m ρ*k^(ρ.re-1)):=by ring
 have apw:Ñ (k+h) ≤ 2*Ñ k:=by
  have:=ĥ (by linarith:0<k+h) (by nlinarith:k+h ≤ k*k); rw[Ļ Q.ne' Q.ne'] at this; linarith
 have hxT:k/T=k^θ₁:=by rw[𝔣 (by positivity),← œ Q]; norm_num
 have av7:V*(k+h)*Ñ (k+h)^2/T+V*k*Ñ k^2/T ≤ h/4:=by
  have h0:0 ≤ Ñ (k+h):=ĵ (by linarith); have hC0:0 ≤ V:=ļ _ _
  have h3:V*(2*k)*(2*Ñ k)^2/T=8*V*(k^θ₁*Ñ k^2):=by rw[← hxT]; field_simp; ring
  have h1:=ř (Ď (î (by linarith:k+h ≤ 2*k) hC0) (Ĉ h0 apw 2) (ĩ _) (by positivity)) ua.le
  have h2:=ř (Ď (î (by linarith:k ≤ 2*k) hC0) (by nlinarith:Ñ k^2 ≤ (2*Ñ k)^2) (ĩ _) (by positivity)) ua.le
  rw[h3] at h1 h2; linarith
 have bdy:h/2 ≤ Ö (k+h)-Ö k:=by
  set D:=Ö (k+h)-Ö k-h
  have hD:|D| ≤ V*(k+h)*Ñ (k+h)^2/T+V*k*Ñ k^2/T+h*S:=by
   rw[← Ě,← Ĺ,show ((D:ℝ):ℂ)=(((Ö (k+h):ℝ):ℂ)-((k+h:ℝ):ℂ)+Z (k+h))-(((Ö k:ℝ):ℂ)-(k:ℂ)+Z k)-(Z (k+h)-Z k) by dsimp[D]; push_cast; ring]
   exact (Ũ _ _).trans (Ŝ ((Ũ _ _).trans (Ŝ (hEF (k+h) (by linarith) (by linarith)) (hEF k a3v hTx))) awr)
  have:=𝕲 D; nlinarith
 have wu:Ö (k+h)-𝔳 (k+h) ≤ h/8:=(Chebyshev.psi_sub_theta_le (by linarith)).trans (by
  have zr:√(k+h) ≤ 2*k^(1/2:ℝ):=by
   rw[Ἵ]; exact (ϲ (by linarith) (by linarith:k+h ≤ 4*k) (by norm_num)).trans_eq
    (by rw[Ϝ (by norm_num) Q.le,show (4:ℝ)^(1/2:ℝ)=2 by rw[show (4:ℝ)=2^(2:ℝ) by norm_num,← Ε (by norm_num)]; norm_num])
  have:2*√(k+h)*Ñ (k+h) ≤ 2*(2*k^(1/2:ℝ))*(2*Ñ k):=Ď (by linarith) apw (ĵ (by linarith)) (by positivity)
  nlinarith[show 0 ≤ k^(1/2:ℝ) by positivity])
 have awt:𝔳 (x:ℝ)<𝔳 (k+h):=by linarith[Chebyshev.theta_le_psi k]
 have ⟨p,Y,hnp,hpy⟩:∃ p:ℕ,p.Prime∧x<p∧(p:ℝ) ≤ k+h:=by
  by_contra hno; push Not at hno
  refine lt_irrefl _ (awt.trans_le ?_)
  unfold 𝔳; rw[Nat.floor_natCast]
  refine Ŷ (λ p Y ↦ ?_) (λ p Y _ ↦ ĵ (by exact_mod_cast (ú.mp Y).2.one_lt.le))
  simp only[ú,ᾬ] at Y ⊢
  refine ⟨⟨Y.1.1,?_⟩,Y.2⟩
  by_contra v7; push Not at v7
  exact absurd ((϶ (by linarith)).mp Y.1.2) (not_le.mpr (hno p Y.2 v7))
 refine ⟨p,Y,hnp,?_⟩
 have G:((p-x:ℕ):ℝ)^3 ≤ (k^((2:ℝ)/3))^3:=pow_le_pow_left₀ (Ĝ _) (by rw[Nat.cast_sub hnp.le]; linarith) 3
 rw[← Real.rpow_natCast (k^_),← Ε Q.le] at G
 norm_num at G; dsimp only[k] at G; exact_mod_cast G
end È
end
section
namespace Ê
open Complex Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Real Interval
noncomputable def Ń (v:ℝ):ℝ:=(v^2-v)/2
lemma 𝓱 {v:ℝ} (g:0 ≤ v) (j:v ≤ 1):|Ń v| ≤ 1/8:=by
 unfold Ń; rw[ö]; constructor <;> nlinarith[ĩ (v-1/2)]
lemma y0 (u:ℝ):|Ń (Ὀ u)| ≤ 1/8:=
 𝓱 (Int.fract_nonneg u) (Int.fract_lt_one u).le
lemma 𝓢 {n:ℕ} {u:ℝ} (k:u∈Icc (n:ℝ) (n+1)):
  Ń (Ὀ u)=Ń (u-n):=by
 rcases ῧ k.2 with h | h
 ·have:Ὀ u=0:=by
   rw[h,show ((n:ℝ)+1)=((n+1:ℕ):ℝ) by push_cast; ring]
   exact Int.fract_natCast _
  rw[this,h]; unfold Ń; ring
 ·have j:⌊u⌋=(n:ℤ):=by
   rw[Int.floor_eq_iff]; push_cast; exact ⟨k.1,h⟩
  rw[Ὀ,j]; push_cast; rfl
noncomputable def ἤ (u:ℝ):ℂ:=Ύ (Ioi 1) (λ u ↦ ((Ń (Ὀ u):ℝ):ℂ)) u
noncomputable def ἅ (s:ℂ):ℂ:=mellin ἤ (-s-1)
noncomputable def ἒ (s:ℂ) (u:ℝ):ℂ:=(u:ℂ)^(-s-2)*((Ń (Ὀ u):ℝ):ℂ)
lemma wq:Measurable λ u:ℝ ↦ ((Ń (Ὀ u):ℝ):ℂ):=by
 apply Complex.measurable_ofReal.comp
 unfold Ń
 have:=(measurable_fract (R:=ℝ))
 fun_prop
lemma ᾖ (s:ℂ) {u:ℝ} (j:0<u):‖ἒ s u‖ ≤ 1/8*u^(-s.re-2):=by
 unfold ἒ
 rw[ĉ,ῠ j,Ĺ,Ě]
 have:=y0 u
 have c:0 ≤ u^(-s-2).re:=by positivity
 simp only[sub_re,neg_re,re_ofNat] at c ⊢
 nlinarith
lemma yj {s:ℂ} (hσ:-1<s.re):IntegrableOn (ἒ s) (Ioi 1):=by
 have hint:IntegrableOn (λ u:ℝ ↦ 1/8*u^(-s.re-2)) (Ioi 1):=
  (rd (by linarith) 𝕹).const_mul _
 refine hint.mono' ?_ ?_
 ·have hc:è (λ u:ℝ ↦ (u:ℂ)^(-s-2)) (Ioi 1):=by
   intro u k
   apply 𝕰
   exact Ĕ u (-s-2) (Or.inr (by linarith[mem_Ioi.mp k]))
  exact (hc.aestronglyMeasurable ῡ).mul
   wq.aestronglyMeasurable
 ·refine (ae_restrict_iff' ῡ).mpr (Û λ u k ↦ ?_)
  exact ᾖ s (by linarith[mem_Ioi.mp k])
lemma ᾑ (s:ℂ):ἅ s=∫ u in Ioi 1,ἒ s u:=by
 unfold ἅ mellin ἤ ἒ
 have e:∀ t:ℝ,(t:ℂ)^(-s-1-1)•Ύ (Ioi 1)
   (λ u ↦ ((Ń (Ὀ u):ℝ):ℂ)) t=
   Ύ (Ioi 1) (λ u:ℝ ↦ (u:ℂ)^(-s-2)*((Ń (Ὀ u):ℝ):ℂ)) t:=by
  intro t
  by_cases j:t∈Ioi 1
  ·rw[nn j,nn j,ύ]
   congr 2; ring
  ·rw[𝔲 j,𝔲 j,smul_zero]
 simp_rw[e]
 rw[setIntegral_indicator ῡ,Ioi_inter_Ioi,
  show ((0:ℝ) ⊔ 1)=1 by norm_num]
lemma 𝓜 {s:ℂ} (hσ:-1<s.re):‖ἅ s‖ ≤ 1/(8*(s.re+1)):=by
 rw[ᾑ]
 calc ‖∫ u in Ioi 1,ἒ s u‖ ≤ ∫ u in Ioi (1:ℝ),1/8*u^(-s.re-2):=by
       apply MeasureTheory.norm_integral_le_of_norm_le
       ·exact (rd (by linarith) 𝕹).const_mul _
       ·refine (ae_restrict_iff' ῡ).mpr (Û λ u j ↦ ?_)
        exact ᾖ s (by linarith[mem_Ioi.mp j])
  _ = 1/(8*(s.re+1)):=by
      rw[ov,integral_Ioi_rpow_of_lt (by linarith) 𝕹,oi]
      have:-s.re-2+1=-(s.re+1):=by ring
      rw[this]
      field_simp
lemma 𝖖 (c:ℂ) {u:ℝ} (b:0<u):
  ÿ (λ y:ℝ ↦ (y:ℂ)^c) (c*(u:ℂ)^(c-1)) u:=
 ((Complex.hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.mpr b)).hasDerivAt).comp_ofReal
lemma zy {s:ℂ} (M:s≠1) {a:ℝ} (P:0<a):
  s*(s+1)*∫ u in a..(a+1),(u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ)=
   -((a:ℂ)^(-s)+((a:ℂ)+1)^(-s))/2+
    (((a:ℂ)+1)^(1-s)-(a:ℂ)^(1-s))/(1-s):=by
 have Q:(1:ℂ)-s≠0:=İ.mpr (ᾆ M)
 set G:ℝ → ℂ:=λ u ↦ -s*((Ń (u-a):ℝ):ℂ)*(u:ℂ)^(-s-1)
     - (((u-a-1/2:ℝ)):ℂ)*(u:ℂ)^(-s)+(u:ℂ)^(1-s)/(1-s) with N
 have F:∀ u∈[[a,a+1]],ÿ G
   (s*(s+1)*((u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ))) u:=by
  intro u B
  rw[Ā (by linarith)] at B
  have j:0<u:=by linarith[B.1]
  have H:ÿ (λ y:ℝ ↦ ((Ń (y-a):ℝ):ℂ)) (((u-a-1/2:ℝ)):ℂ) u:=by
   have:ÿ (λ y:ℝ ↦ Ń (y-a)) (u-a-1/2) u:=by
    unfold Ń
    have C:=((𝔮 u).sub_const a)
    have h2:=(C.pow 2).sub C
    have h3:=h2.div_const 2
    refine (show ÿ (λ y:ℝ ↦ ((y-a)^2-(y-a))/2) _ u from h3).congr_deriv ?_
    first | (norm_num[id]; done) | (norm_num[id]; ring)
   exact this.ofReal_comp
  have ara:ÿ (λ y:ℝ ↦ (((y-a-1/2:ℝ)):ℂ)) 1 u:=by
   have:=(((𝔮 u).sub_const a).sub_const (1/2)).ofReal_comp
   simpa using this
  have C:=𝖖 (-s-1) j
  have h2:=𝖖 (-s) j
  have h3:=𝖖 (1-s) j
  have D:=(((H.const_mul (-s)).mul C).sub (ara.mul h2)).add (h3.div_const (1-s))
  refine (show ÿ G _ u from D).congr_deriv ?_
  rw[show -s-1-1=-s-2 by ring,show (1-s-1:ℂ)=-s by ring]
  have K:(u:ℂ)^(-s-1)=(u:ℂ)^(-s-2)*(u:ℂ):=by
   rw[show -s-1=(-s-2)+1 by ring,cpow_add _ _ (by exact_mod_cast j.ne'),cpow_one]
  have E:(u:ℂ)^(-s)=(u:ℂ)^(-s-2)*(u:ℂ)^2:=by
   rw[show (u:ℂ)^2=(u:ℂ)^(2:ℂ) by norm_cast, ←  cpow_add _ _ (by exact_mod_cast j.ne')]
   ring_nf
  rw[K,E]
  unfold Ń
  push_cast
  field_simp
  ring
 have q:ø
   (λ u:ℝ ↦ s*(s+1)*((u:ℂ)^(-s-2)*((Ń (u-a):ℝ):ℂ))) Ė a (a+1):=by
  apply ᾦ
  intro u B
  rw[Ā (by linarith)] at B
  have j:0<u:=by linarith[B.1]
  apply 𝕰
  apply p4 continuousAt_const
  apply p4
  ·exact Ĕ u (-s-2) (Or.inr j.ne')
  ·unfold Ń; fun_prop
 rw[ ←  ὥ,Ą F q]
 simp only[N]
 have L:Ń (a-a)=0:=by unfold Ń; ring
 have J:Ń (a+1-a)=0:=by unfold Ń; ring
 rw[L,J]
 push_cast
 ring
lemma yr {s:ℂ} (C:s≠1) (hσ:-1<s.re) (N:ℕ):
  s*(s+1)*∫ u in (1:ℝ)..(N+1),ἒ s u=
   -(∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s)+(1+((N:ℂ)+1)^(-s))/2+
    (((N:ℂ)+1)^(1-s)-1)/(1-s):=by
 have H:(1:ℂ)-s≠0:=İ.mpr (ᾆ C)
 induction N with
 | zero=>simp
 | succ N ih=>
  have k:∀ a b:ℝ,1 ≤ a → a ≤ b → ø (ἒ s) Ė a b:=by
   intro a b G B
   rw[m5 B]
   exact (yj hσ).mono_set (λ u q ↦ by
    simp only[mem_Ioi]; linarith[q.1])
  have F:(0:ℝ) ≤ N:=Ĝ N
  rw[ ←  gz (b:=(N:ℝ)+1)
   (k 1 _ ì (by linarith)) (k _ _ (by linarith) (by push_cast; linarith))]
  have A:∫ u in ((N:ℝ)+1)..(((N+1:ℕ):ℝ)+1),ἒ s u=
    ∫ u in ((N:ℝ)+1)..((N:ℝ)+1+1),
     (u:ℂ)^(-s-2)*((Ń (u-((N:ℝ)+1)):ℝ):ℂ):=by
   push_cast
   apply 𝕷
   intro u q
   rw[Ā (by linarith)] at q
   unfold ἒ
   have:=𝓢 (n:=N+1) (u:=u) (by push_cast; exact q)
   push_cast at this
   rw[this]
  rw[Ᾱ,ih,A,zy C (by linarith)]
  rw[ἱ (λ n:ℕ ↦ 1/((n:ℂ)+1)^s) (N+1)]
  push_cast
  have D:((N:ℂ)+1+1)^(-s)=1/((N:ℂ)+1+1)^s:=by
   rw[cpow_neg,ώ]
  have E:((N:ℂ)+1)^(-s)=1/((N:ℂ)+1)^s:=by
   rw[cpow_neg,ώ]
  rw[D,E]
  ring
lemma vf {w:ℂ} (k:w.re<0):
  ď (λ N:ℕ ↦ ((N:ℂ)+1)^w) Ć (𝓝 0):=by
 rw[o9]
 have e:∀ N:ℕ,‖((N:ℂ)+1)^w‖=((N:ℝ)+1)^w.re:=by
  intro N
  have:=ó (Nat.succ_pos N) w
  push_cast at this; exact this
 simp_rw[e]
 have j:ď (λ N:ℕ ↦ (N:ℝ)+1) Ć Ć:=
  tendsto_atTop_add_const_right _ 1 l6
 have:=(s3 (y:=-w.re) (by linarith)).comp j
 refine this.congr (λ N ↦ ?_)
 simp only[Ᾰ,neg_neg]
lemma yk {s:ℂ} (hσ:1<s.re):
  Î s=1/(s-1)+1/2-s*(s+1)*ἅ s:=by
 have D:s≠1:=by intro h; rw[h] at hσ; simp at hσ
 have G:(1:ℂ)-s≠0:=İ.mpr (ᾆ D)
 have hI:ď (λ N:ℕ ↦ s*(s+1)*∫ u in (1:ℝ)..(N+1),ἒ s u) Ć
   (𝓝 (s*(s+1)*ἅ s)):=by
  rw[ᾑ]
  apply Tendsto.const_mul
  exact intervalIntegral_tendsto_integral_Ioi 1 (yj (by linarith))
   (tendsto_atTop_add_const_right _ 1 l6)
 have hS:ď (λ N:ℕ ↦ ∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s) Ć
   (𝓝 (Î s)):=by
  rw[og hσ]
  have hsum:ä λ n:ℕ ↦ 1/((n:ℂ)+1)^s:=by
   have:=(ά 1).mpr (j7.mpr hσ)
   simpa using this
  exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
 have hA:=vf (w:=-s) (by simp; linarith)
 have hB:=vf (w:=1-s) (by simp; linarith)
 have F:ď (λ N:ℕ ↦ -(∑ n∈Ĵ (N+1),1/((n:ℂ)+1)^s)+
   (1+((N:ℂ)+1)^(-s))/2+(((N:ℂ)+1)^(1-s)-1)/(1-s)) Ć
   (𝓝 (-Î s+(1+0)/2+(0-1)/(1-s))):=
  ((hS.neg.add ((hA.const_add 1).div_const 2)).add ((hB.sub_const 1).div_const (1-s)))
 have C:=ub (hI.congr (λ N ↦ yr D (by linarith) N)) F
 have:(0-1)/(1-s)=1/(s-1):=by
  rw[zero_sub,ᾧ, ←  𝖇,neg_sub]
 rw[this] at C
 linear_combination C
lemma ᾌ (u:ℝ):‖ἤ u‖ ≤ 1/8:=by
 unfold ἤ
 by_cases h:u∈Ioi 1
 ·rw[nn h,Ĺ,Ě]; exact y0 u
 ·rw[𝔲 h,Ἇ]; norm_num
lemma 𝓖:Measurable ἤ:=wq.indicator ῡ
lemma x3 {s:ℂ} (hσ:-1<s.re):ë ℂ ἅ s:=by
 have j:LocallyIntegrableOn ἤ (Ioi 0):=by
  apply LocallyIntegrable.locallyIntegrableOn
  apply (locallyIntegrable_const (((1/8:ℝ)):ℂ)).mono 𝓖.aestronglyMeasurable
  refine Û (λ u ↦ ?_)
  rw[Ĺ,Ě,Ċ (by norm_num)]
  exact ᾌ u
 have q:ἤ =O[Ć] (λ u:ℝ ↦ u^(-(0:ℝ))):=by
  apply IsBigO.of_bound (1/8)
  refine Û (λ u ↦ ?_)
  simp only[𝕶,Real.rpow_zero,Č,ĝ]
  exact ᾌ u
 have k:ἤ =O[𝓝[>] 0] (λ u:ℝ ↦ u^(-(-s.re-2))):=by
  apply IsBigO.of_bound 0
  have:∀ᶠ u in 𝓝[>] (0:ℝ),u<1:=nhdsWithin_le_nhds (Iio_mem_nhds 𝕹)
  filter_upwards[this] with u D
  unfold ἤ
  rw[𝔲 (by simp; linarith)]
  simp
 have C:=mellin_differentiableAt_of_isBigO_rpow j q (s:=-s-1) (by simp; linarith)
  k (by simp)
 show ë ℂ (λ s ↦ mellin ἤ (-s-1)) s
 exact C.comp (f:=λ s:ℂ ↦ -s-1) s (by fun_prop)
noncomputable def Κ (s:ℂ):ℂ:=1+(s-1)/2-(s-1)*s*(s+1)*ἅ s
lemma x4 {s:ℂ} (hσ:-1<s.re):Ð s=Κ s:=by
 set U:Set ℂ:={s:ℂ | -1<s.re} with B
 have F:IsOpen U:=ᾂ Χ ό
 have y7:Convex ℝ U:=s4 (-1)
 have h1:õ ℂ Ð U:=
  (Ξ.differentiableOn).analyticOnNhd F
 have G:õ ℂ Κ U:=by
  apply pe _ F
  intro z ñ
  have H:=x3 (s:=z) ñ
  apply ὼ
  unfold Κ
  fun_prop
 have j:Ð =ᶠ[𝓝 2] Κ:=by
  have:∀ᶠ z in 𝓝 (2:ℂ),1<z.re:=
   (ᾂ Χ ό).mem_nhds (by norm_num)
  filter_upwards[this] with z ñ
  have D:z≠1:=by intro h; rw[h] at ñ; simp at ñ
  have A:z-1≠0:=İ.mpr D
  have h:=yk ñ
  rw[mg D] at h
  calc Ð z=(z-1)*((z-1)⁻¹*Ð z):=by
        rw[ ←  ϋ,mul_inv_cancel₀ A,Œ]
   _=(z-1)*(1/(z-1)+1/2-z*(z+1)*ἅ z):=by rw[h]
   _=Κ z:=by unfold Κ; field_simp
 exact h1.eqOn_of_preconnected_of_eventuallyEq G y7.isPreconnected
  (by norm_num[B]) j hσ
lemma 𝓰 {s:ℂ} (hσ:-1<s.re) (c:s≠1):
  Î s=1/(s-1)+1/2-s*(s+1)*ἅ s:=by
 have j:s-1≠0:=İ.mpr c
 rw[mg c,x4 hσ]
 unfold Κ
 field_simp
lemma Ώ {s:ℂ} (hσ:-1<s.re) (d:s≠1):
  ‖Î s‖ ≤ 1/‖s-1‖+1/2+‖s‖*‖s+1‖/(8*(s.re+1)):=by
 rw[𝓰 hσ d]
 have k:=𝓜 hσ
 calc ‖1/(s-1)+1/2-s*(s+1)*ἅ s‖
    ≤  ‖1/(s-1)‖+‖(1/2:ℂ)‖+‖s*(s+1)*ἅ s‖:=by
       refine (Ũ _ _).trans ?_
       gcongr
       exact Ś _ _
  _ ≤ 1/‖s-1‖+1/2+‖s‖*‖s+1‖/(8*(s.re+1)):=by
      rw[ź,Č,ĉ,ĉ]
      have:‖(1/2:ℂ)‖=1/2:=by simp
      rw[this]
      have j:0 ≤ ‖s‖*‖s+1‖:=by positivity
      calc 1/‖s-1‖+1/2+‖s‖*‖s+1‖*‖ἅ s‖
         ≤  1/‖s-1‖+1/2+‖s‖*‖s+1‖*(1/(8*(s.re+1))):=by gcongr
       _=_:=by ring
lemma 𝖙 {s:ℂ} (P:-9/10 ≤ s.re) (H:s.re ≤ 4) (B:1 ≤ |s.im|):
  ‖Î s‖ ≤ 40*s.im^2:=by
 have C:s≠1:=by intro h; rw[h] at B; simp at B; linarith
 have N:=Ώ (by linarith) C
 have L:|s.im| ≤ ‖s-1‖:=by
  have:=ň (s-1); simpa using this
 have k:‖s‖ ≤ 5*|s.im|:=by
  have:=Ἣ s
  have:|s.re| ≤ 4:=abs_le.mpr ⟨by linarith,H⟩
  linarith
 have f:‖s+1‖ ≤ 6*|s.im|:=by
  have j:=Ἣ (s+1)
  have K:|(s+1).re| ≤ 5:=by simp; rw[ö]; constructor <;> linarith
  have E:(s+1).im=s.im:=by simp
  rw[E] at j
  linarith
 have G:1/‖s-1‖ ≤ 1:=by
  rw[ō (by linarith)]; linarith
 have q:s.im^2=|s.im|^2:=(é _).symm
 have J:‖s‖*‖s+1‖ ≤ 30*s.im^2:=by
  rw[q]
  have:=Ď k f (ċ _) (by positivity)
  nlinarith
 have O:(8:ℝ)/10 ≤ 8*(s.re+1):=by linarith
 have D:‖s‖*‖s+1‖/(8*(s.re+1)) ≤ 38*s.im^2:=by
  rw[ĕ (by linarith)]
  have:0 ≤ s.im^2:=ĩ _
  nlinarith
 have:1 ≤ s.im^2:=by rw[q]; nlinarith
 linarith
open scoped ArithmeticFunction.Moebius
open Metric
abbrev ux:=@Å.ux
lemma ᾕ {s:ℂ} (E:3/2 ≤ s.re):1/3 ≤ ‖Î s‖:=by
 have A:1<s.re:=by linarith
 have g:=qj A
 rw[rn A] at g
 have k:ä λ n:ℕ ↦ ‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=
  summable_norm_iff.mpr (mf.mpr A)
 have B:∀ n:ℕ,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖ ≤ (n:ℝ)^(-(1+1/2:ℝ)):=by
  intro n
  rw[r4]
  split_ifs with z
  ·positivity
  ·have D:(1:ℝ) ≤ n:=by exact_mod_cast Ὺ.mpr z
   have hμ:‖((μ n:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast 𝔧
   calc ‖((μ n:ℤ):ℂ)‖/(n:ℝ)^s.re ≤ 1/(n:ℝ)^s.re:=
         ř hμ (by positivity)
    _=(n:ℝ)^(-s.re):=by rw[Ἶ (by linarith),ώ]
    _ ≤ (n:ℝ)^(-(1+1/2:ℝ)):=ĺ D (by linarith)
 have G:‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ 3:=by
  calc ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖ ≤ ∑' n,‖ũ (λ n:ℕ ↦ (μ n:ℂ)) s n‖:=ᾡ k
   _ ≤ ∑' n:ℕ,(n:ℝ)^(-(1+1/2:ℝ)):=
       𝕱 B k (ᾤ.mpr (by norm_num))
   _ ≤ 1+1/(1/2):=
       lh (λ n ↦ by positivity) (ux (by norm_num))
   _=3:=by norm_num
 have z:=ĸ norm g
 rw[ĉ,Č] at z
 by_contra C
 push Not at C
 have F:0 ≤ ‖ý (λ n:ℕ ↦ (μ n:ℂ)) s‖:=ċ _
 nlinarith[ċ (Î s)]
lemma 𝖏 {ρ:ℂ} (b:ρ≠1):AnalyticAt ℂ Î ρ:=
 s5 ρ b
export Ç (ŕ)
lemma Ό {ρ:ℂ} (j:ρ≠1):
  Õ Ð ρ=Õ Î ρ:=by
 have k:Ð =ᶠ[𝓝 ρ] (λ s ↦ s-1)*Î:=by
  filter_upwards[ᾁ.mem_nhds j] with s z
  exact ŕ z
 rw[analyticOrderAt_congr k,o0 (by fun_prop) (𝖏 j)]
 have q:Õ (λ s:ℂ ↦ s-1) ρ=0:=
  ώ.mpr (Or.inr (İ.mpr j))
 rw[q,ϟ]
lemma vv {U:Set ℂ} {ρ:ℂ} (x:ρ≠1) (B:ρ∈U):
  ş Ð U ρ=(Ï Î ρ:ℤ):=by
 have hA:AnalyticAt ℂ Ð ρ:=Ξ.analyticAt ρ
 have j:MeromorphicOn Ð U:=
  λ z _ ↦ (Ξ.analyticAt z).meromorphicAt
 rw[qh j B,hA.meromorphicOrderAt_eq,Ό x]
 unfold Ï
 generalize Õ Î ρ=k
 induction k using 𝖀 <;> simp
lemma 𝓓 {t:ℝ} (H:4 ≤ |t|):
  ((∑ᶠ u,ş Ð (Ò ((3/2:ℂ)+t *I) (11/5)) u:ℤ)
   : ℝ) ≤ 12*Ñ (1800*t^2):=by
 set k:ℂ:=(3/2:ℂ)+t *I with E
 have K:k.re=3/2:=by simp[E]
 have P:k.im=t:=by simp[E]
 have F:0< |t|:=by linarith
 have U:k≠1:=by intro h; have:=ĸ im h; simp[E] at this; rw[this] at H; simp at H; linarith
 have O:|t|/3 ≤ ‖Ð k‖:=by
  rw[ŕ U,ĉ]
  have Y:|t| ≤ ‖k-1‖:=by
   have:=ň (k-1); simpa [P] using this
  have W:=ᾕ (s:=k) (by rw[K])
  calc |t|/3=|t| *(1/3):=by ring
   _ ≤ ‖k-1‖*‖Î k‖:=Ď Y W (by norm_num) (ċ _)
 have X:Ð k≠0:=by
  intro h; rw[h,Ἇ] at O; linarith
 have C:∀ z∈sphere k |(12/5:ℝ)|,‖Ð z‖ ≤ 600*|t|^3:=by
  intro z ñ
  rw[mem_sphere,Ċ (by norm_num),Ņ] at ñ
  have tu:|z.re-3/2| ≤ 12/5:=by
   have:=ϡ (z-k); simp[E] at this; rw[ñ] at this; exact this
  have um:|z.im-t| ≤ 12/5:=by
   have:=ň (z-k); simp[E] at this; rw[ñ] at this; exact this
  have a4q:=abs_le.mp tu
  have D:|t|-12/5 ≤ |z.im|:=by
   have:=ἕ t z.im; rw[ὂ] at this; linarith
  have G:|z.im| ≤ |t|+12/5:=by
   have:=ἕ z.im t; linarith
  have Z:z≠1:=by
   intro h; rw[h] at D; simp at D; linarith
  rw[ŕ Z,ĉ]
  have L:=𝖙 (s:=z) (by linarith) (by linarith) (by linarith)
  have T:‖z-1‖ ≤ |t|+53/10:=by
   have:=Ἣ (z-1)
   have Y:|(z-1).re| ≤ 29/10:=by simp; rw[ö]; constructor <;> linarith
   have W:(z-1).im=z.im:=by simp
   rw[W] at this; linarith
  have zr:z.im^2 ≤ (|t|+12/5)^2:=by
   rw[ ←  é]; exact Ĉ (Ŕ _) G 2
  have hA:|t|+53/10 ≤ 12/5*|t|:=by linarith
  have hB:|t|+12/5 ≤ 12/5*|t|:=by linarith
  calc ‖z-1‖*‖Î z‖ ≤ (12/5*|t|)*(40*(12/5*|t|)^2):=by
        apply Ď (T.trans hA) _ (ċ _) (by positivity)
        calc ‖Î z‖ ≤ 40*z.im^2:=L
         _ ≤ 40*(12/5*|t|)^2:=by
             have:=Ĉ (by positivity) hB 2
             nlinarith
   _ ≤ 600*|t|^3:=by nlinarith[Ķ F 3]
 have w6:(1:ℝ) ≤ 600*|t|^3:=by
  have:(64:ℝ) ≤ |t|^3:=by
   have:=Ĉ (by norm_num) H 3; norm_num at this; linarith
  linarith
 have J:=p8 (c:=k) (r:=11/5) (R:=12/5)
  (M:=600*|t|^3) (by norm_num) (by norm_num) w6
  (λ z _ ↦ Ξ.analyticAt z) X C
 rw[Ċ (by norm_num:(0:ℝ)<11/5)] at J
 refine J.trans ?_
 have V:0<‖Ð k‖:=Ἧ.mpr X
 have Q:Ñ (600*|t|^3/‖Ð k‖) ≤ Ñ (1800*t^2):=by
  apply ĥ (by positivity)
  rw[ĕ V, ←  é t]
  nlinarith[Ķ F 2]
 have N:1/12 ≤ Ñ (12/5/(11/5)):=by
  have:=ἠ (show (0:ℝ)<12/5/(11/5) by norm_num)
  norm_num at this ⊢; linarith
 have S:0 ≤ Ñ (1800*t^2):=ĵ (by nlinarith[é t,Ķ F 2])
 calc Ñ (600*|t|^3/‖Ð k‖)/Ñ (12/5/(11/5))
    ≤  Ñ (1800*t^2)/Ñ (12/5/(11/5)):=
       ř Q (by linarith)
  _ ≤ Ñ (1800*t^2)/(1/12):=
      Ş S (by norm_num) N
  _=12*Ñ (1800*t^2):=by ring
lemma 𝖓 {t:ℝ} (K:4 ≤ |t|):
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò ((3/2:ℂ)+t *I) (11/5)},
   (Ï Î ρ:ℝ) ≤ 12*Ñ (1800*t^2):=by
 set B:=Ò ((3/2:ℂ)+t *I) (11/5) with H
 have j:(1:ℂ)∉B:=by
  intro h
  rw[H,Ἑ,Ņ] at h
  have:=ň (1-((3/2:ℂ)+t *I))
  simp at this; linarith
 have A:{ρ:ℂ | Î ρ=0∧ρ∈B}.Finite:=by
  apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,s8⟩
  exact ⟨s8,h0⟩
 rw[Ϛ _ A]
 have G:𝔯 (ş Ð B) ⊆ ↑A.toFinset:=by
  intro u z
  have g:u∈B:=(ş Ð B).supportWithinDomain z
  have E:u≠1:=λ h ↦ j (h ▸ g)
  rw[ŉ,Ğ]
  refine ⟨?_,g⟩
  by_contra ñ
  apply z
  rw[vv E g]
  have:Õ Î u=0:=
   ώ.mpr (Or.inr ñ)
  simp[Ï,this]
 have J:=𝓓 K
 rw[k7 _ G] at J
 push_cast at J
 refine ī (ϐ ?_) J
 apply û rfl
 intro ρ s8
 rw[Ğ] at s8
 have L:ρ≠1:=λ h ↦ j (h ▸ s8.2)
 rw[vv L s8.2]
 push_cast; rfl
end Ê
end
section
namespace Á
open Complex Set Filter Topology intervalIntegral MeasureTheory
open scoped Interval Real
noncomputable def ϳ (f:ℂ → ℂ) (a b c d:ℝ):ℂ:=
 (∫ σ:ℝ in a..b,f (σ+c*I))-(∫ σ:ℝ in a..b,f (σ+d*I))
  + I*(∫ t:ℝ in c..d,f (b+t *I))-I*(∫ t:ℝ in c..d,f (a+t *I))
lemma yl {f:ℂ → ℂ} {a b c d:ℝ}
  (j:à ℂ f ([[a,b]] ×ℂ [[c,d]])):ϳ f a b c d=0:=by
 have:=integral_boundary_rect_eq_zero_of_differentiableOn f (a+c*I) (b+d*I)
  (by simpa using j)
 simpa [ϳ,ύ] using this
lemma agx (z w:ℂ) (t:ℝ):ÿ (λ t:ℝ ↦ z+t *w) w t:=by
 have:=((𝔮 t).ofReal_comp.mul_const w).const_add z
 simpa using this
lemma 𝖒 {z w:ℂ} {u v:ℝ} (k:∀ t∈[[u,v]],z+t *w∈slitPlane):
  ∫ t in u..v,w/(z+t *w)=log (z+v*w)-log (z+u*w):=by
 have B:∀ t∈[[u,v]],z+t *w≠0:=λ t j ↦ slitPlane_ne_zero (k t j)
 apply Ą
 ·intro t j
  have F:=(Complex.hasDerivAt_log (k t j)).comp t (agx z w t)
  have E:w/(z+t *w)=(z+t *w)⁻¹*w:=by rw[div_eq_inv_mul]
  rw[E]; exact F
 ·apply ᾦ
  exact Ἢ.div (by fun_prop) B
lemma z8 {z:ℂ} (h:0<z.im):log z-log (-z)=π*I:=by
 apply Ὥ <;> simp[Complex.log_re,Complex.log_im,arg_neg_eq_arg_sub_pi_of_im_pos h]
lemma z9 {z:ℂ} (h:z.im<0):log z-log (-z)=-(π*I):=by
 apply Ὥ <;> simp[Complex.log_re,Complex.log_im,arg_neg_eq_arg_add_pi_of_im_neg h]
lemma agy {a b c d:ℝ} {p:ℂ} (K:a<p.re) (N:p.re<b) (J:c<p.im)
  (M:p.im<d):ϳ (λ s ↦ 1/(s-p)) a b c d=2*π*I:=by
 set j:ℂ:=a+c*I-p
 set q:ℂ:=b+c*I-p
 set A:ℂ:=b+d*I-p
 set k:ℂ:=a+d*I-p
 have F:∫ σ:ℝ in a..b,1/((σ:ℂ)+c*I-p)=log q-log j:=by
  have:=𝖒 (z:=c*I-p) (w:=1) (u:=a) (v:=b) (λ t _ ↦ by
   rw[mem_slitPlane_iff]; right; simp; intro h; linarith)
  have e:(λ σ:ℝ ↦ 1/((σ:ℂ)+c*I-p))=λ σ:ℝ ↦ 1/(c*I-p+σ*1):=by
   funext σ; congr 1; ring
  rw[e,this]
  congr 2 <;> ring
 have E:∫ σ:ℝ in a..b,1/((σ:ℂ)+d*I-p)=log A-log k:=by
  have:=𝖒 (z:=d*I-p) (w:=1) (u:=a) (v:=b) (λ t _ ↦ by
   rw[mem_slitPlane_iff]; right; simp; intro h; linarith)
  have e:(λ σ:ℝ ↦ 1/((σ:ℂ)+d*I-p))=λ σ:ℝ ↦ 1/(d*I-p+σ*1):=by
   funext σ; congr 1; ring
  rw[e,this]
  congr 2 <;> ring
 have C:∫ t:ℝ in c..d,1/((b:ℂ)+t *I-p)=-I*(log A-log q):=by
  have:=𝖒 (z:=b-p) (w:=I) (u:=c) (v:=d) (λ t _ ↦ by
   rw[mem_slitPlane_iff]; left; simp; linarith)
  have e:(λ t:ℝ ↦ 1/((b:ℂ)+t *I-p))=λ t:ℝ ↦ -I*(I/(b-p+t *I)):=by
   funext t; rw[ ←  Ὢ,neg_mul,I_mul_I,neg_neg]; congr 1; ring
  rw[e,ὥ,this]
  congr 3 <;> simp only[q,A] <;> ring
 have H:∫ t:ℝ in c..d,1/((a:ℂ)+t *I-p)=-I*(log (-k)-log (-j)):=by
  have:=𝖒 (z:=p-a) (w:=-I) (u:=c) (v:=d) (λ t _ ↦ by
   rw[mem_slitPlane_iff]; left; simp; linarith)
  have e:(λ t:ℝ ↦ 1/((a:ℂ)+t *I-p))=
    λ t:ℝ ↦ -I*(-I/(p-a+t *-I)):=by
   funext t
   rw[ ←  Ὢ,neg_mul_neg,I_mul_I,ᾧ, ←  𝖇]
   congr 1; ring
  rw[e,ὥ,this]
  congr 3 <;> simp only[j,k] <;> ring
 have D:log k-log (-k)=π*I:=z8 (by simp[k]; linarith)
 have G:log j-log (-j)=-(π*I):=z9 (by simp[j]; linarith)
 simp only[ϳ]
 rw[F,E,C,H]
 linear_combination D-G+(log (-k)-log (-j)-(log A-log q))*I_mul_I
lemma ὔ {f g:ℂ → ℂ} {R:Set ℂ} (P:Finset ℂ) (r:ℂ → ℂ) {γ:ℝ → ℂ}
  (xe:â γ) {u v:ℝ} (z:∀ t∈[[u,v]],γ t∈R)
  (j:∀ t∈[[u,v]],∀ p∈P,γ t≠p) (C:è g R)
  (B:∀ s∈R,s∉P → f s=g s+∑ p∈P,r p/(s-p)):
  ∫ t in u..v,f (γ t)=(∫ t in u..v,g (γ t))+∑ p∈P,r p*∫ t in u..v,1/(γ t-p):=by
 have E:∫ t in u..v,f (γ t)=∫ t in u..v,(g (γ t)+∑ p∈P,r p/(γ t-p)):=
  integral_congr (λ t k ↦ B _ (z t k) (λ D ↦ j t k _ D rfl))
 have q:∀ p∈P,ø (λ t ↦ r p/(γ t-p)) Ė u v:=by
  intro p A
  apply ᾦ
  exact Ἢ.div (xe.continuousOn.sub Ἢ)
   (λ t k ↦ İ.mpr (j t k p A))
 rw[E,pl,intervalIntegral.integral_finsetSum q]
 ·congr 1
  apply û rfl
  intro p _
  rw[ ←  ὥ]
  congr 1; funext t; rw[ᾥ]
 ·exact (C.comp xe.continuousOn z).intervalIntegrable
 ·apply ᾦ
  apply continuousOn_finsetSum
  intro p A
  exact Ἢ.div (xe.continuousOn.sub Ἢ)
   (λ t k ↦ İ.mpr (j t k p A))
lemma w7 {f g:ℂ → ℂ} {a b c d:ℝ} (P:Finset ℂ) (r:ℂ → ℂ)
  (C:∀ p∈P,a<p.re∧p.re<b∧c<p.im∧p.im<d)
  (G:è g ([[a,b]] ×ℂ [[c,d]]))
  (x:∀ s∈[[a,b]] ×ℂ [[c,d]],s∉P → f s=g s+∑ p∈P,r p/(s-p)):
  ϳ f a b c d=ϳ g a b c d+2*π*I*∑ p∈P,r p:=by
 have A:∀ τ:ℝ,â λ σ:ℝ ↦ (σ:ℂ)+τ*I:=λ τ ↦ by fun_prop
 have D:∀ τ:ℝ,â λ t:ℝ ↦ (τ:ℂ)+t *I:=λ τ ↦ by fun_prop
 have O:=ὔ P r (A c) (u:=a) (v:=b)
  (λ t z ↦ by simp[ė,z]) (λ t _ p j h ↦ by
   have:=ĸ im h; simp at this; linarith[(C p j).2.2.1]) G x
 have N:=ὔ P r (A d) (u:=a) (v:=b)
  (λ t z ↦ by simp[ė,z]) (λ t _ p j h ↦ by
   have:=ĸ im h; simp at this; linarith[(C p j).2.2.2]) G x
 have J:=ὔ P r (D b) (u:=c) (v:=d)
  (λ t z ↦ by simp[ė,z]) (λ t _ p j h ↦ by
   have:=ĸ re h; simp at this; linarith[(C p j).2.1]) G x
 have U:=ὔ P r (D a) (u:=c) (v:=d)
  (λ t z ↦ by simp[ė,z]) (λ t _ p j h ↦ by
   have:=ĸ re h; simp at this; linarith[(C p j).1]) G x
 have H:∀ p∈P,(∫ σ:ℝ in a..b,1/((σ:ℂ)+c*I-p))
   - (∫ σ:ℝ in a..b,1/((σ:ℂ)+d*I-p))
   + I*(∫ t:ℝ in c..d,1/((b:ℂ)+t *I-p))
   - I*(∫ t:ℝ in c..d,1/((a:ℂ)+t *I-p))=2*π*I:=by
  intro p j
  obtain ⟨S,Q,M,K⟩:=C p j
  have:=agy S Q M K
  simpa [ϳ] using this
 simp only[ϳ]
 rw[O,N,J,U]
 have E:(∑ p∈P,r p*∫ σ:ℝ in a..b,1/((σ:ℂ)+c*I-p))
   - (∑ p∈P,r p*∫ σ:ℝ in a..b,1/((σ:ℂ)+d*I-p))
   + I*(∑ p∈P,r p*∫ t:ℝ in c..d,1/((b:ℂ)+t *I-p))
   - I*(∑ p∈P,r p*∫ t:ℝ in c..d,1/((a:ℂ)+t *I-p))
   = 2*π*I*∑ p∈P,r p:=by
  rw[Ħ,Ħ, ←  Ἡ, ←  ἁ,
    ←  Ἡ,Ħ]
  apply û rfl
  intro p j
  linear_combination r p*H p j
 linear_combination E
noncomputable def Ō (y c T:ℝ):ℂ:=
 ∫ t:ℝ in (-T)..T,(y:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)
lemma zg {y:ℝ} (j:0<y) (k:y≠1) (u v:ℝ):
  ∫ σ in u..v,y^σ=(y^v-y^u)/Ñ y:=by
 have B:Ñ y≠0:=by
  intro h
  rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact k h; linarith]
 rw[Ą (f:=λ σ ↦ y^σ/Ñ y)]
 ·ring
 ·intro σ _
  have:=((Real.hasStrictDerivAt_const_rpow j σ).hasDerivAt).div_const (Ñ y)
  rwa[Ὢ,div_self B,ĝ] at this
 ·exact (Χ.rpow 𝕸 λ _ ↦ Or.inl j.ne').intervalIntegrable _ _
lemma ᾘ {y:ℝ} (g:0<y) (s:ℂ) (B:ℝ) (f:0<B) (d:B ≤ ‖s‖):
  ‖(y:ℂ)^s/s‖ ≤ y^s.re/B:=by
 rw[ź,ῠ g]
 exact Ş (by positivity) f d
lemma 𝖍 {y:ℝ} (q:0<y) (C:y≠1) {u v τ:ℝ} (A:u ≤ v)
  (B:τ≠0):
  ‖∫ σ:ℝ in u..v,(y:ℂ)^((σ:ℂ)+τ*I)/((σ:ℂ)+τ*I)‖ ≤ 
   (y^v-y^u)/(|τ| *Ñ y):=by
 have j:0< |τ|:=ῥ.mpr B
 calc _ ≤ ∫ σ in u..v,y^σ/|τ|:=by
       apply 𝕿 A
       ·refine Û (λ σ _ ↦ ?_)
        have:=ᾘ q ((σ:ℂ)+τ*I) |τ| j (by
         have:=ň ((σ:ℂ)+τ*I); simpa using this)
        simpa using this
       ·exact ((Χ.rpow 𝕸 λ _ ↦ Or.inl q.ne').div_const
         _).intervalIntegrable _ _
  _ = (y^v-y^u)/(|τ| *Ñ y):=by
      rw[pk,zg q C]
      field_simp
lemma 𝓣 {y c T:ℝ} (E:0<y) (G:y<1) (Z:0<c) (M:0<T):
  ‖Ō y c T‖ ≤ 2*y^c/(T*(-Ñ y)):=by
 have hL:Ñ y<0:=Real.log_neg E G
 set f:ℂ → ℂ:=λ s ↦ (y:ℂ)^s/s
 have A:∀ U,c<U → ‖Ō y c T‖ ≤ 2*y^c/(T*(-Ñ y))+2*T/U:=by
  intro U D
  have C:0<U:=Z.trans D
  have F:ϳ f c U (-T) T=0:=by
   apply yl
   intro s N
   rw[ė] at N
   have Q:c ≤ s.re:=by
    have:=N.1; rw[Ā D.le] at this; exact this.1
   have W:s≠0:=λ h ↦ by rw[h] at Q; simp at Q; linarith
   apply ὼ
   apply 𝖉 _ ū W
   exact (ū).const_cpow (Or.inl (by exact_mod_cast E.ne'))
  simp only[ϳ,f] at F
  have Y:I*Ō y c T=(∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+(-T:ℝ)*I)/
    ((σ:ℂ)+(-T:ℝ)*I))-(∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+T*I)/
    ((σ:ℂ)+T*I))+I*∫ t:ℝ in (-T)..T,(y:ℂ)^((U:ℂ)+t *I)/
    ((U:ℂ)+t *I):=by
   unfold Ō; linear_combination -F
  have hB:=𝖍 E G.ne D.le (τ:=-T) (by linarith)
  have S:=𝖍 E G.ne D.le (τ:=T) (by linarith)
  have V:‖∫ t:ℝ in (-T)..T,(y:ℂ)^((U:ℂ)+t *I)/((U:ℂ)+t *I)‖ ≤ 
    1/U*|T-(-T)|:=by
   apply gs
   intro t _
   have:=ᾘ E ((U:ℂ)+t *I) U C (by
    have:=ϡ ((U:ℂ)+t *I); simp at this
    rw[Ċ C] at this; exact this)
   refine this.trans ?_
   simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
    ŵ]
   gcongr
   exact Real.rpow_le_one E.le G.le C.le
  have X:|T-(-T)|=2*T:=by rw[Ċ (by linarith)]; ring
  rw[X] at V
  have K:‖Ō y c T‖=‖I*Ō y c T‖:=by simp
  rw[K,Y]
  have h1:=Ũ ((∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+(-T:ℝ)*I)/
    ((σ:ℂ)+(-T:ℝ)*I))) (∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+T*I)/
    ((σ:ℂ)+T*I))
  have h2:=Ś ((∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+(-T:ℝ)*I)/
    ((σ:ℂ)+(-T:ℝ)*I))-(∫ σ:ℝ in c..U,(y:ℂ)^((σ:ℂ)+T*I)/
    ((σ:ℂ)+T*I))) (I*∫ t:ℝ in (-T)..T,(y:ℂ)^((U:ℂ)+t *I)/
    ((U:ℂ)+t *I))
  rw[ĉ,ᾱ,Œ] at h2
  have J:|(-T)|=T:=by rw[ſ,Ċ M]
  have H:|T|=T:=Ċ M
  rw[J] at hB; rw[H] at S
  have hyU:0 ≤ y^U:=by positivity
  have e1:(y^U-y^c)/(T*Ñ y) ≤ y^c/(T*(-Ñ y)):=by
   have hd:0<T*(-Ñ y):=by nlinarith
   rw[show (y^U-y^c)/(T*Ñ y)=(y^c-y^U)/(T*(-Ñ y)) by
    rw[ ←  neg_div_neg_eq]; ring_nf]
   exact ř (by linarith) hd.le
  have e2:2*y^c/(T*(-Ñ y))=y^c/(T*(-Ñ y))+
    y^c/(T*(-Ñ y)):=by ring
  have e3:1/U*(2*T)=2*T/U:=by ring
  linarith
 apply ge_of_tendsto (f:=λ U ↦ 2*y^c/(T*(-Ñ y))+2*T/U) (x:=Ć)
 ·have:=(ί (x:=2*y^c/(T*(-Ñ y)))).add
   ((ί (x:=2*T)).div_atTop tendsto_id)
  simpa using this
 ·filter_upwards[eventually_gt_atTop c] with U D using A U D
lemma Ὸ {y c T:ℝ} (G:1<y) (hc:0<c) (H:0<T):
  ‖Ō y c T-2*π‖ ≤ 2*y^c/(T*Ñ y):=by
 have F:0<y:=by linarith
 have hL:0<Ñ y:=ϑ G
 have V:(y:ℂ)≠0:=by exact_mod_cast F.ne'
 set f:ℂ → ℂ:=λ s ↦ (y:ℂ)^s/s
 set g:ℂ → ℂ:=dslope (λ s ↦ (y:ℂ)^s) 0
 have hgd:ç ℂ g:=by
  have:à ℂ g univ:=(differentiableOn_dslope 𝔨).mpr
   (λ z _ ↦ ((ū).const_cpow (Or.inl V)).differentiableWithinAt)
  exact λ z ↦ (this z (mem_univ z)).differentiableAt 𝔨
 have C:∀ U,0<U → 
   ‖Ō y c T-2*π‖ ≤ 2*y^c/(T*Ñ y)+2*T/U:=by
  intro U E
  have D:=w7 (f:=f) (g:=g) (a:=-U) (b:=c) (c:=-T) (d:=T)
   {0} (λ _ ↦ 1)
   (by
    intro p Y; rw[nx] at Y; subst Y
    simp only[zero_re,zero_im]; exact ⟨by linarith,hc,by linarith,H⟩)
   hgd.continuous.continuousOn
   (by
    intro s _ X
    rw[nx] at X
    simp only[f,g,nw]
    rw[ti _ X,q8,cpow_zero]
    simp only[Ϻ]
    rw[ ←  add_div,sub_add_cancel])
  have Q:ϳ g (-U) c (-T) T=0:=yl hgd.differentiableOn
  rw[Q,ϟ,nw] at D
  simp only[ϳ,f] at D
  set B:=∫ σ:ℝ in (-U)..c,(y:ℂ)^((σ:ℂ)+((-T:ℝ):ℂ)*I)/
      ((σ:ℂ)+((-T:ℝ):ℂ)*I)
  set N:=∫ σ:ℝ in (-U)..c,(y:ℂ)^((σ:ℂ)+(T:ℂ)*I)/((σ:ℂ)+(T:ℂ)*I)
  set M:=∫ t:ℝ in (-T)..T,(y:ℂ)^(((-U:ℝ):ℂ)+t *I)/(((-U:ℝ):ℂ)+t *I)
  have hP:I*(Ō y c T-2*π)=N-B+I*M:=by
   unfold Ō; linear_combination D
  have hB:=𝖍 F G.ne' (u:=-U) (v:=c) (by linarith) (τ:=-T)
   (by linarith)
  have z1:=𝖍 F G.ne' (u:=-U) (v:=c) (by linarith) (τ:=T)
   (by linarith)
  have K:‖M‖ ≤ 1/U*|T-(-T)|:=by
   apply gs
   intro t _
   have:=ᾘ F (((-U:ℝ):ℂ)+t *I) U E (by
    have:=ϡ (((-U:ℝ):ℂ)+t *I); simp at this
    rw[Ċ E] at this; simpa using this)
   refine this.trans ?_
   simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
    ŵ]
   gcongr
   exact Ῡ G.le (by linarith)
  have xj:|T-(-T)|=2*T:=by rw[Ċ (by linarith)]; ring
  rw[xj] at K
  have R:|(-T)|=T:=by rw[ſ,Ċ H]
  have J:|T|=T:=Ċ H
  rw[R] at hB; rw[J] at z1
  have S:‖Ō y c T-2*π‖=‖I*(Ō y c T-2*π)‖:=by simp
  rw[S,hP]
  have h1:=Ũ N B
  have h2:=Ś (N-B) (I*M)
  rw[ĉ,ᾱ,Œ] at h2
  have hyU:0<y^(-U):=by positivity
  have e1:(y^c-y^(-U))/(T*Ñ y) ≤ y^c/(T*Ñ y):=
   ř (by linarith) (by positivity)
  have e2:2*y^c/(T*Ñ y)=y^c/(T*Ñ y)+
    y^c/(T*Ñ y):=by ring
  have e3:1/U*(2*T)=2*T/U:=by ring
  linarith
 apply ge_of_tendsto (f:=λ U ↦ 2*y^c/(T*Ñ y)+2*T/U) (x:=Ć)
 ·have:=(ί (x:=2*y^c/(T*Ñ y))).add
   ((ί (x:=2*T)).div_atTop tendsto_id)
  simpa using this
 ·filter_upwards[eventually_gt_atTop 0] with U Z using C U Z
lemma v9 {y c:ℝ} (j:0<y) (k:0<c):
  â λ t:ℝ ↦ (y:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I):=by
 have g:(y:ℂ)≠0:=by exact_mod_cast j.ne'
 apply Continuous.div
 ·exact Continuous.const_cpow (by fun_prop) (Or.inl g)
 ·fun_prop
 ·intro t h
  have:=ĸ re h
  simp at this; linarith
lemma w1 {y c:ℝ} (j:0<y) (q:0<c) (t:ℝ):
  ‖(y:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)‖ ≤ 2*y^c/(c+|t|):=by
 have f:=ϡ ((c:ℂ)+t *I)
 have k:=ň ((c:ℂ)+t *I)
 simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
  ŵ,add_im,mul_im,ϟ] at f k
 rw[Ċ q] at f
 have:=ᾘ j ((c:ℂ)+t *I) ((c+|t|)/2) (by positivity) (by linarith)
 simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
  ŵ] at this
 calc _ ≤ y^c/((c+|t|)/2):=this
  _=2*y^c/(c+|t|):=by rw[𝔱]; ring
lemma ym {c T K:ℝ} (q:0<c) (k:0 ≤ T):
  ∫ t in (0:ℝ)..T,K/(c+t)=K*(Ñ (c+T)-Ñ c):=by
 rw[Ą (f:=λ t ↦ K*Ñ (c+t))]
 ·simp only[ŵ]; ring
 ·intro t j
  rw[Ā k] at j
  have h:=(((hasDerivAt_id' t).const_add c).log (by linarith[j.1])).const_mul K
  exact h.congr_deriv (by ring)
 ·apply ᾦ
  apply Ἢ.div (by fun_prop)
  intro t j
  rw[Ā k] at j
  linarith[j.1]
lemma aoo {y c T:ℝ} (D:0<y) (q:0<c) (C:0 ≤ T):
  ‖Ō y c T‖ ≤ 4*y^c*(Ñ (c+T)-Ñ c):=by
 set F:ℝ → ℂ:=λ t ↦ (y:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)
 have hF:â F:=v9 D q
 have H:Ō y c T=(∫ t in (0:ℝ)..T,F (-t))+∫ t in (0:ℝ)..T,F t:=by
  have E:= oc (a:=0) (b:=T) F
  simp only[𝕶] at E
  rw[E]
  unfold Ō
  rw[gz (hF.intervalIntegrable _ _)
   (hF.intervalIntegrable _ _)]
 have k:∀ G:ℝ → ℂ,(∀ t,0 ≤ t → ‖G t‖ ≤ 2*y^c/(c+t)) → 
   ‖∫ t in (0:ℝ)..T,G t‖ ≤ 2*y^c*(Ñ (c+T)-Ñ c):=by
  intro G J
  rw[ ←  ym q C]
  apply 𝕿 C
  ·exact Û (λ t j ↦ J t j.1.le)
  ·apply ᾦ
   apply Ἢ.div (by fun_prop)
   intro t j
   rw[Ā C] at j
   linarith[j.1]
 have L:=k (λ t ↦ F (-t)) (λ t j ↦ by
  have:=w1 D q (-t)
  rwa[ſ,ġ j] at this)
 have K:=k F (λ t j ↦ by
  have:=w1 D q t
  rwa[ġ j] at this)
 rw[H]
 calc _ ≤ ‖∫ t in (0:ℝ)..T,F (-t)‖+‖∫ t in (0:ℝ)..T,F t‖:=Ś _ _
  _ ≤ _:=by linarith
open ArithmeticFunction
export Ê (ux)
lemma z2 {a:ℝ} (c:0<a):ä λ n:ℕ ↦ (n:ℝ)^(-(1+a)):=
 ᾤ.mpr (by linarith)
lemma aku {a:ℝ} (c:0<a):∑' n:ℕ,(n:ℝ)^(-(1+a)) ≤ 1+1/a:=
 lh (λ n ↦ by positivity) (ux c)
lemma w8 {δ:ℝ} (B:0<δ) (n:ℕ):
  Λ n*(n:ℝ)^(-(1+δ)) ≤ 2/δ*(n:ℝ)^(-(1+δ/2)):=by
 rcases ό n with rfl | k
 ·simp only[mw,ql,þ]; positivity
 have j:(0:ℝ)<n:=by exact_mod_cast k
 have A:Λ n ≤ (n:ℝ)^(δ/2)/(δ/2):=
  vonMangoldt_le_log.trans (np j.le (by linarith))
 have z:(n:ℝ)^(δ/2)*(n:ℝ)^(-(1+δ))=(n:ℝ)^(-(1+δ/2)):=by
  rw[ ←  œ j]; ring_nf
 calc Λ n*(n:ℝ)^(-(1+δ)) ≤ (n:ℝ)^(δ/2)/(δ/2)*(n:ℝ)^(-(1+δ)):=
       ą A (by positivity)
  _=2/δ*(n:ℝ)^(-(1+δ/2)):=by rw[ ←  z,𝔱]; ring
lemma vg {δ:ℝ} (c:0<δ):
  ä λ n:ℕ ↦ Λ n*(n:ℝ)^(-(1+δ)):=
 ὖ (λ n ↦ Ģ ò (by positivity))
  (w8 c) ((z2 (half_pos c)).mul_left _)
lemma aan {δ:ℝ} (j:0<δ):
  ∑' n:ℕ,Λ n*(n:ℝ)^(-(1+δ)) ≤ 2/δ*(1+2/δ):=by
 calc _ ≤ ∑' n:ℕ,2/δ*(n:ℝ)^(-(1+δ/2)):=
       𝕱 (w8 j) (vg j)
        ((z2 (half_pos j)).mul_left _)
  _=2/δ*∑' n:ℕ,(n:ℝ)^(-(1+δ/2)):=𝕮
  _ ≤ 2/δ*(1+2/δ):=by
      have:=aku (half_pos j)
      rw[one_div_div] at this
      exact î this (by positivity)
lemma aas {x:ℝ} (j:0 ≤ x) (n:ℕ) (s:ℂ):
  ((x/n:ℝ):ℂ)^s=(x:ℂ)^s/(n:ℂ)^s:=by
 rw[ofReal_div,div_cpow_ofReal_nonneg j (Ĝ n),ofReal_natCast]
lemma ai2 {x c T:ℝ} (G:0<x) (U:1<c):
  HasSum (λ n:ℕ ↦ (Λ n:ℂ)*Ō (x/n) c T)
   (∫ t:ℝ in (-T)..T,ý (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I)*
    ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I))):=by
 have N:0<c:=by linarith
 set F:ℕ → ℝ → ℂ:=λ n t ↦ 
  (Λ n:ℂ)*(((x/n:ℝ):ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)) with C
 have J:∀ n,â (F n):=by
  intro n
  rcases ό n with rfl | B
  ·simp only[C,ql,ofReal_zero,þ]; exact Χ
  ·exact Χ.mul
    (v9 (Ἅ G (by exact_mod_cast B)) N)
 have E:ä λ n:ℕ ↦ Λ n*(x/n)^c/c:=by
  have h1:ä λ n:ℕ ↦ Λ n*(n:ℝ)^(-(1+(c-1))):=
   vg (by linarith)
  refine (h1.mul_left (x^c/c)).congr (λ n ↦ ?_)
  rcases ό n with rfl | B
  ·simp
  ·have O:(0:ℝ)<n:=by exact_mod_cast B
   rw[ri G.le O.le,show -(1+(c-1))=-c by ring,Ἶ O.le]
   field_simp
 have A:∀ n:ℕ,∀ t:ℝ,‖F n t‖ ≤ Λ n*(x/n)^c/c:=by
  intro n t
  rcases ό n with rfl | B
  ·simp[C]
  ·have Q:0<x/n:=Ἅ G (by exact_mod_cast B)
   have:=ᾘ Q ((c:ℂ)+t *I) c N (by
    have:=ϡ ((c:ℂ)+t *I); simp at this
    rwa[Ċ N] at this)
   simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
    ŵ] at this
   simp only[C,ĉ,Ĺ,Ě,
    ġ (ò:0 ≤ Λ n)]
   rw[Ὢ]
   exact î this ò
 have K:∀ t:ℝ,HasSum (λ n ↦ F n t) (ý (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I)*
       ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I))):=by
  intro t
  have P:1<((c:ℂ)+t *I).re:=by simp; linarith
  have h:=(LSeriesSummable_vonMangoldt P).hasSum.mul_right
   ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I))
  have e:(λ n ↦ F n t)=λ i ↦ ũ (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I) i*
    ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)):=by
   funext n
   rcases ό n with rfl | B
   ·simp[C]
   ·rw[rj B.ne',C]
    simp only
    rw[aas G.le]
    ring
  rw[e]; exact h
 have D:=intervalIntegral.hasSum_integral_of_dominated_convergence (μ:=Ė)
  (a:=-T) (b:=T) (F:=F)
  (f := λ t ↦ ý (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I)*
      ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)))
  (λ n _ ↦ Λ n*(x/n)^c/c)
  (λ n ↦ (J n).aestronglyMeasurable)
  (λ n ↦ Û (λ t _ ↦ A n t))
  (Û (λ t _ ↦ E))
  𝖅
  (Û (λ t _ ↦ K t))
 simp only[C,ὥ] at D
 exact D
lemma ab7 (M:ℕ):
  ∑ k∈Ĵ M,(1:ℝ)/(k+1) ≤ 1+Ñ M:=by
 have h:=nb M
 have e:((č M:ℚ):ℝ)=∑ k∈Ĵ M,(1:ℝ)/(k+1):=by
  simp[č]
 linarith
lemma aea (m N:ℕ) (D:m ≤ N):
  ∑ n∈Ĵ (N+1),(1:ℝ)/(|(n:ℝ)-m|+1) ≤ 2*(1+Ñ (N+1)):=by
 rw[ ←  Finset.sum_range_add_sum_Ico _ (show m ≤ N+1 by omega)]
 have B:=ab7 (N+1)
 have x:∀ M ≤ N+1,∑ k∈Ĵ M,(1:ℝ)/(k+1) ≤ 
   ∑ k∈Ĵ (N+1),(1:ℝ)/(k+1):=
  λ M A ↦ Ŷ (jn.mpr A)
   (λ _ _ _ ↦ by positivity)
 have G:∑ n∈Ĵ m,(1:ℝ)/(|(n:ℝ)-m|+1) ≤ 
   ∑ k∈Ĵ m,(1:ℝ)/(k+1):=by
  rw[ ←  q4 (λ n:ℕ ↦ (1:ℝ)/(|(n:ℝ)-m|+1)) m]
  apply đ
  intro j z
  rw[ŏ] at z
  have:((m-1-j:ℕ):ℝ)=m-1-j:=by
   rw[Nat.sub_sub,ὁ (by omega)]; push_cast; ring
  rw[this,show (m:ℝ)-1-j-m=-(1+j) by ring,ſ,
   ġ (by positivity)]
  apply Ἴ (by positivity); linarith
 have E:∑ n∈Finset.Ico m (N+1),(1:ℝ)/(|(n:ℝ)-m|+1)=
   ∑ k∈Ĵ (N+1-m),(1:ℝ)/(k+1):=by
  rw[ᾅ]
  apply û rfl
  intro k _
  push_cast
  rw[show (m:ℝ)+k-m=k by ring,ġ (Ĝ k)]
 have J:=x m (by omega)
 have C:=x (N+1-m) (by omega)
 push_cast at B
 linarith
lemma aop {x:ℝ} (j:0 ≤ x) (n:ℕ) (h:1 ≤ |(n:ℝ)-x|):
  1/|(n:ℝ)-x| ≤ 3/(|(n:ℝ)-⌊x⌋₊|+1):=by
 have q:=ὦ j
 have k:=ᾨ x
 have u:|(n:ℝ)-⌊x⌋₊| ≤ |(n:ℝ)-x|+1:=by
  calc |(n:ℝ)-⌊x⌋₊|=|((n:ℝ)-x)+(x-⌊x⌋₊)|:=by ring_nf
   _ ≤ |(n:ℝ)-x|+|x-⌊x⌋₊|:=abs_add_le _ _
   _ ≤ |(n:ℝ)-x|+1:=by
       rw[ġ (show (0:ℝ) ≤ x-⌊x⌋₊ by linarith)]; linarith
 rw[ħ (by linarith) (by positivity)]
 linarith
noncomputable def ņ (x:ℝ) (n:ℕ):ℂ:=if (n:ℝ) ≤ x then 2*(π:ℂ) else 0
lemma 𝓲 (n:ℕ) (P:ℂ) (x:ℝ):
  ‖(Λ n:ℂ)*P-(Λ n:ℂ)*ņ x n‖=Λ n*‖P-ņ x n‖:=by
 rw[ ←  mul_sub,ĉ,Ĺ,Ě,
  ġ (ò:0 ≤ Λ n)]
lemma aye {x c T:ℝ} (F:0<x) (C:0<c) (q:0<T) {n:ℕ} (H:0<n)
  (E:(n:ℝ) ≤ x/2∨2*x ≤ n):
  ‖Ō (x/n) c T-ņ x n‖ ≤ 2*(x/n)^c/(T*Ñ 2):=by
 have B:(0:ℝ)<n:=by exact_mod_cast H
 have G:0<Ñ 2:=ϑ (by norm_num)
 have D:0<x/n:=Ἅ F B
 rcases E with h | h
 ·have z:ņ x n=2*(π:ℂ):=by unfold ņ; rw[ô (by linarith)]
  have k:2 ≤ x/n:=by rw[Ĥ B]; linarith
  have A:Ñ 2 ≤ Ñ (x/n):=ĥ (by norm_num) k
  rw[z]
  refine (Ὸ (by linarith) C q).trans ?_
  apply Ş (by positivity) (by positivity)
  exact î A q.le
 ·have z:ņ x n=0:=by unfold ņ; rw[ã (by linarith)]
  have k:x/n ≤ 2⁻¹:=by
   rw[ĕ B]; linarith
  have A:Ñ 2 ≤ -Ñ (x/n):=by
   have:=ĥ D k
   rw[Real.log_inv] at this; linarith
  rw[z,Ϻ]
  refine (𝓣 D (by linarith) C q).trans ?_
  apply Ş (by positivity) (by positivity)
  exact î A q.le
lemma ayf {x c T:ℝ} (K:0<x) (q:0<c) (G:(2:ℝ)^c ≤ 2*Ù 1)
  (A:0<T) {n:ℕ} (O:x/2<n) (N:(n:ℝ)<2*x) (L:1 ≤ |(n:ℝ)-x|):
  ‖Ō (x/n) c T-ņ x n‖ ≤ 8*Ù 1*x/(T*|(n:ℝ)-x|):=by
 have k:(0:ℝ)<n:=by linarith
 have B:0<x/n:=Ἅ K k
 have M:0< |(n:ℝ)-x|:=by linarith
 have P:0<Ù 1:=ĳ 1
 rcases lt_or_gt_of_ne (show (n:ℝ)≠x by intro h; rw[h,Α,abs_zero] at L; linarith)
  with v7 | hgt
 ·have D:ņ x n=2*(π:ℂ):=by unfold ņ; rw[ô v7.le]
  have C:1<x/n:=by rw[Ά k]; linarith
  have J:x/n ≤ 2:=by rw[ĕ k]; linarith
  have H:(x/n)^c ≤ 2*Ù 1:=
   (ϲ B.le J q.le).trans G
  have E:|(n:ℝ)-x|=x-n:=by rw[ὂ,Ċ (by linarith)]
  have F:|(n:ℝ)-x|/x ≤ Ñ (x/n):=by
   have:=ἠ B
   rw[inv_div] at this
   rw[E]
   calc (x-n)/x=1-n/x:=by field_simp
    _ ≤ _:=this
  rw[D]
  refine (Ὸ C q A).trans ?_
  calc 2*(x/n)^c/(T*Ñ (x/n)) ≤ 2*(x/n)^c/(T*(|(n:ℝ)-x|/x)):=
        Ş (by positivity) (by positivity)
         (î F A.le)
   _=2*(x/n)^c*x/(T*|(n:ℝ)-x|):=by field_simp
   _ ≤ 8*Ù 1*x/(T*|(n:ℝ)-x|):=by
       apply ř _ (by positivity)
       nlinarith
 ·have D:ņ x n=0:=by unfold ņ; rw[ã (by linarith)]
  have C:x/n<1:=by rw[div_lt_one k]; linarith
  have H:(x/n)^c ≤ 1:=Real.rpow_le_one B.le C.le q.le
  have E:|(n:ℝ)-x|=n-x:=Ċ (by linarith)
  have F:|(n:ℝ)-x|/(2*x) ≤ -Ñ (x/n):=by
   have:=ἠ (Ἅ k K)
   rw[inv_div] at this
   have e:Ñ (n/x)=-Ñ (x/n):=by
    rw[ ←  Real.log_inv,inv_div]
   rw[E, ←  e]
   calc ((n:ℝ)-x)/(2*x) ≤ ((n:ℝ)-x)/n:=
         Ş (by linarith) k (by linarith)
    _=1-x/n:=by field_simp
    _ ≤ _:=this
  rw[D,Ϻ]
  refine (𝓣 B C q A).trans ?_
  calc 2*(x/n)^c/(T*-Ñ (x/n)) ≤ 
        2*(x/n)^c/(T*(|(n:ℝ)-x|/(2*x))):=
        Ş (by positivity) (by positivity)
         (î F A.le)
   _=4*(x/n)^c*x/(T*|(n:ℝ)-x|):=by field_simp; ring
   _ ≤ 8*Ù 1*x/(T*|(n:ℝ)-x|):=by
       apply ř _ (by positivity)
       have:1 ≤ Ù 1:=by linarith[ϓ 1]
       nlinarith
lemma auu {x c T:ℝ} (J:2 ≤ x) (C:1 ≤ c) (g:(2:ℝ)^c ≤ 2*Ù 1)
  (D:0 ≤ T) {n:ℕ} (h:|(n:ℝ)-x|<1):
  ‖Ō (x/n) c T-ņ x n‖ ≤ 8*Ù 1*Ñ (c+T)+2*π:=by
 have H:=abs_lt.mp h
 have q:(0:ℝ)<n:=by linarith
 have z:0<x/n:=Ἅ (by linarith) q
 have k:x/n ≤ 2:=by rw[ĕ q]; linarith
 have G:(x/n)^c ≤ 2*Ù 1:=
  (ϲ z.le k (by linarith)).trans g
 have B:=aoo z (by linarith:(0:ℝ)<c) D
 have F:0 ≤ Ñ c:=ĵ C
 have E:0 ≤ Ñ (c+T):=ĵ (by linarith)
 have A:‖ņ x n‖ ≤ 2*π:=by
  unfold ņ; split_ifs
  ·simp[Ċ Ŗ]
  ·simp[Ŗ.le]
 calc ‖Ō (x/n) c T-ņ x n‖ ≤ ‖Ō (x/n) c T‖+‖ņ x n‖:=Ũ _ _
  _ ≤ 4*(x/n)^c*(Ñ (c+T)-Ñ c)+2*π:=Ŝ B A
  _ ≤ 8*Ù 1*Ñ (c+T)+2*π:=by
      have K:0 ≤ (x/n)^c:=by positivity
      nlinarith
noncomputable def ŭ (x:ℝ):ℝ:=1+1/Ñ x
lemma aqo {x:ℝ} (k:0 ≤ x):
  ∑' n:ℕ,(Λ n:ℂ)*ņ x n=2*π*(Ö x:ℂ):=by
 rw[tsum_eq_sum (s:=𝔫 0 ⌊x⌋₊)]
 ·rw[Chebyshev.psi_eq_sum_Icc]
  push_cast
  rw[Ħ]
  apply û rfl
  intro n j
  have:(n:ℝ) ≤ x:=by
   have:=(ē.mp j).2
   exact (϶ k).mp this
  unfold ņ; rw[ô this]; ring
 ·intro n j
  have:¬ (n:ℝ) ≤ x:=by
   intro h
   apply j
   exact ē.mpr ⟨ῑ _,rv h⟩
  unfold ņ; rw[ã this,ê]
lemma ayg {L e d:ℝ} (B:d ≤ L) (f:0.6931471803<d) (x:e<2.7182818286)
  (_:0<e):4*e *L*(1+2*L)/d ≤ 60*L^2:=by
 have z:0<L:=by linarith
 rw[ĕ (by linarith)]
 have A:1 ≤ 1.5*L:=by linarith
 have q:L*(1+2*L) ≤ 3.5*L^2:=by nlinarith
 have j:4*e *(L*(1+2*L)) ≤ 4*2.7182818286*(3.5*L^2):=
  Ď (by linarith) q (by positivity) (by norm_num)
 have k:60*L^2*0.6931471803 ≤ 60*L^2*d:=
  î f.le (by positivity)
 have:=ĩ L
 calc 4*e *L*(1+2*L)=4*e *(L*(1+2*L)):=by ring
  _ ≤ 4*2.7182818286*(3.5*L^2):=j
  _ ≤ 60*L^2*0.6931471803:=by linarith
  _ ≤ 60*L^2*d:=k
lemma ayh {L e A B:ℝ} (C:0.69 ≤ L) (d:e<2.7182818286) (f:0 ≤ A)
  (k:A ≤ 2*L) (j:0 ≤ B) (z:B ≤ 3*L):48*e *A*(1+B) ≤ 1200*L^2:=by
 have w:A*(1+B) ≤ 2*L*(4.5*L):=Ď k (by linarith) (by linarith) (by linarith)
 have q:0 ≤ A*(1+B):=by positivity
 have x:e *(A*(1+B)) ≤ 2.7182818286*(2*L*(4.5*L)):=
  Ď d.le w q (by norm_num)
 have:=ĩ L
 calc 48*e *A*(1+B)=48*(e *(A*(1+B))):=by ring
  _ ≤ 48*(2.7182818286*(2*L*(4.5*L))):=by linarith
  _ ≤ 1200*L^2:=by nlinarith
lemma ayi {L e A C p:ℝ} (q:0.69 ≤ L) (j:e<2.7182818286) (_:0<e)
  (k:p<3.15) (_:0<p) (_:0 ≤ A) (f:A ≤ 2*L) (c:0 ≤ C) (d:C ≤ 3*L):
  2*(A*(8*e *C+2*p)) ≤ 300*L^2:=by
 have w:e *C ≤ 2.7182818286*(3*L):=Ď j.le d c (by norm_num)
 have g:8*e *C+2*p ≤ 75*L:=by nlinarith
 have z:A*(8*e *C+2*p) ≤ 2*L*(75*L):=
  Ď f g (by positivity) (by linarith)
 nlinarith
set_option maxHeartbeats 1000000 in
lemma aoq {x T:ℝ} (hx:2 ≤ x) (hT:2 ≤ T) (hTx:T ≤ 2*x):
  ‖(∫ t:ℝ in (-T)..T,ý (λ n ↦ (Λ n:ℂ)) ((ŭ x:ℂ)+t *I)*
      ((x:ℂ)^((ŭ x:ℂ)+t *I)/((ŭ x:ℂ)+t *I)))-
   2*π*(Ö x:ℂ)‖ ≤ 2500*x*Ñ x^2/T:=by
 set L:=Ñ x with acu
 have Q:0<x:=by linarith
 have ua:0<T:=by linarith
 have aay:0.6931471803<Ñ 2:=ὠ
 have hL2:Ñ 2 ≤ L:=ĥ (by norm_num) hx
 have vc:0<L:=by linarith
 have he:Ù 1<2.7182818286:=ὣ
 have he0:0<Ù 1:=ĳ 1
 have hpi:π<3.15:=ἔ
 set c:=ŭ x with bc0
 have Y:c=1+1/L:=rfl
 have hiL:0<1/L:=uc.mpr vc
 have ber:1/L ≤ 1.5:=by rw[ĕ vc]; linarith
 have hc1:1<c:=by rw[Y]; linarith
 have hxc:x^c=Ù 1*x:=by
  rw[ἂ Q,Y, ←  acu,Ᾱ,ĝ,ῄ vc.ne',
   Į,ϛ Q]; ring
 have h2c:(2:ℝ)^c ≤ 2*Ù 1:=by
  rw[ἂ (by norm_num),Y,Ᾱ,ĝ,Į,
   ϛ (by norm_num)]
  gcongr
  rw[ᾥ,ō vc]; exact hL2
 have hA:=ai2 (T:=T) Q hc1
 set m:=⌊x⌋₊ with hm
 set N:=⌊2*x⌋₊ with hN
 have hmx:=ὦ Q.le
 have hxm:=ᾨ x
 have hN2:(N:ℝ) ≤ 2*x:=ὦ (by linarith)
 have an6:2*x<N+1:=ᾨ (2*x)
 have hmN:m ≤ N:=Nat.floor_le_floor (by linarith)
 set E:ℕ → ℂ:=λ n ↦ (Λ n:ℂ)*Ō (x/n) c T-(Λ n:ℂ)*ņ x n with hE
 have hJs:ä λ n:ℕ ↦ (Λ n:ℂ)*ņ x n:=by
  apply summable_of_ne_finset_zero (s:=𝔫 0 m)
  intro n V
  have:¬ (n:ℝ) ≤ x:=by
   intro h
   apply V
   exact ē.mpr ⟨ῑ _,rv h⟩
  unfold ņ; rw[ã this,ê]
 have yc:(∫ t:ℝ in (-T)..T,ý (λ n ↦ (Λ n:ℂ)) ((c:ℂ)+t *I)*
       ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)))-2*π*(Ö x:ℂ)=
   ∑' n,E n:=by
  rw[ ←  aqo Q.le, ←  hA.tsum_eq]
  exact (hA.summable.tsum_sub hJs).symm
 rw[yc]
 set W:ℝ:=2*x^c/(T*Ñ 2) with X
 set b:ℕ → ℝ:=λ n ↦ W*(Λ n*(n:ℝ)^(-(1+1/L))) with hb
 set w:ℕ → ℝ:=λ n ↦ if x/2<n∧(n:ℝ)<2*x then ‖E n‖ else 0 with hw
 have Z:0<W:=by positivity
 have hb0:∀ n,0 ≤ b n:=λ n ↦ 
  Ģ Z.le (Ģ ò (by positivity))
 have hbs:ä b:=(vg hiL).mul_left W
 have hws:HasSum w (∑ n∈Ĵ (N+1),w n):=by
  apply hasSum_sum_of_ne_finset_zero
  intro n V
  rw[ŏ,not_lt] at V
  have:(N:ℝ)+1 ≤ n:=by exact_mod_cast V
  simp only[hw]
  rw[ã (by intro h; linarith[h.2])]
 have hle:∀ n,‖E n‖ ≤ b n+w n:=by
  intro n
  by_cases P:x/2<n∧(n:ℝ)<2*x
  ·simp only[hw,ô P]; linarith[hb0 n]
  ·simp only[hw,ã P,ŵ]
   rcases ό n with rfl | V
   ·have:E 0=0:=by simp[hE]
    rw[this,Ἇ]; exact hb0 0
   ·have xp:(n:ℝ) ≤ x/2∨2*x ≤ n:=by
     by_cases h:(n:ℝ) ≤ x/2
     ·exact Or.inl h
     ·right; push Not at h P; exact P h
    simp only[hE]
    rw[𝓲]
    have hf:=aye (c:=c) Q (by linarith) ua V xp
    calc Λ n*‖Ō (x/n) c T-ņ x n‖ ≤ 
          Λ n*(2*(x/n)^c/(T*Ñ 2)):=
          î hf ò
     _ = b n:=by
         simp only[hb,X]
         rw[ri Q.le (Ĝ _), ←  Y,
          Ἶ (Ĝ _)]
         field_simp
 have u5:=tsum_of_norm_bounded (hbs.hasSum.add hws) hle
 have hbt:∑' n,b n ≤ W*(2/(1/L)*(1+2/(1/L))):=by
  simp only[hb]
  rw[𝕮]
  exact î (aan hiL) Z.le
 set A:=Ñ (2*x) with as5
 set Cc:=Ñ (c+T) with bc1
 have hA0:0<A:=ϑ (by linarith)
 have x9:0 ≤ Cc:=ĵ (by linarith)
 set G:ℝ:=24*Ù 1*x*A/T with w6
 set U:ℝ:=A*(8*Ù 1*Cc+2*π) with hM2
 have bae:0 ≤ G:=by positivity
 have baf:0 ≤ U:=by have:=Ŗ; positivity
 have hwn:∀ n∈Ĵ (N+1),w n ≤ 
   G*(1/(|(n:ℝ)-m|+1))+(if |(n:ℝ)-x|<1 then U else 0):=by
  intro n _
  have bes:0 ≤ (if |(n:ℝ)-x|<1 then U else 0):=by split_ifs <;> linarith
  by_cases P:x/2<n∧(n:ℝ)<2*x
  ·simp only[hw,ô P]
   have v8:(0:ℝ)<n:=by linarith[P.1]
   have hΛ:Λ n ≤ A:=vonMangoldt_le_log.trans (ĥ v8 P.2.le)
   simp only[hE]
   rw[𝓲]
   by_cases D:|(n:ℝ)-x|<1
   ·rw[ô D]
    have h1:=auu hx hc1.le h2c ua.le D
    have h2:0 ≤ 8*Ù 1*Ñ (c+T)+2*π:=by
     have:=Ŗ; positivity
    have h3:Λ n*‖Ō (x/n) c T-ņ x n‖ ≤ U:=
     calc _ ≤ Λ n*(8*Ù 1*Ñ (c+T)+2*π):=
           î h1 ò
      _ ≤ A*(8*Ù 1*Ñ (c+T)+2*π):=
          ą hΛ h2
    have:0 ≤ G*(1/(|(n:ℝ)-m|+1)):=by positivity
    linarith
   ·rw[ã D,ŵ]
    push Not at D
    have h1:=ayf Q (by linarith) h2c ua P.1 P.2 D
    have h4:=aop Q.le n D
    have hd:0< |(n:ℝ)-x|:=by linarith
    calc Λ n*‖Ō (x/n) c T-ņ x n‖ ≤ 
          Λ n*(8*Ù 1*x/(T*|(n:ℝ)-x|)):=
          î h1 ò
     _ ≤ A*(8*Ù 1*x/(T*|(n:ℝ)-x|)):=
         ą hΛ (by positivity)
     _=A*8*Ù 1*x/T*(1/|(n:ℝ)-x|):=by field_simp
     _ ≤ A*8*Ù 1*x/T*(3/(|(n:ℝ)-m|+1)):=
         î h4 (by positivity)
     _=G*(1/(|(n:ℝ)-m|+1)):=by simp only[w6]; field_simp; ring
  ·simp only[hw,ã P]
   have:0 ≤ G*(1/(|(n:ℝ)-m|+1)):=by positivity
   linarith
 have aa0:((Ĵ (N+1)).filter (λ n:ℕ ↦ |(n:ℝ)-x|<1)).card ≤ 2:=by
  have uj:(Ĵ (N+1)).filter (λ n:ℕ ↦ |(n:ℝ)-x|<1) ⊆ {m,m+1}:=by
   intro n V
   rw[ú] at V
   have h:=abs_lt.mp V.2
   have h1:m<n+1:=by exact_mod_cast (by linarith:(m:ℝ)<n+1)
   have h2:n< m+2:=by exact_mod_cast (by linarith:(n:ℝ)< m+2)
   rw[Ἰ,nx]
   omega
  calc _ ≤ ({m,m+1}:Finset ℕ).card:=Ž uj
   _ ≤ ({m+1}:Finset ℕ).card+1:=Finset.card_insert_le _ _
   _=2:=by simp
 have a07:∑ n∈Ĵ (N+1),w n ≤ 
   G*(2*(1+Ñ (N+1)))+2*U:=by
  calc ∑ n∈Ĵ (N+1),w n ≤ ∑ n∈Ĵ (N+1),
        (G*(1/(|(n:ℝ)-m|+1))+(if |(n:ℝ)-x|<1 then U else 0)):=
        đ hwn
   _ = G*∑ n∈Ĵ (N+1),(1/(|(n:ℝ)-m|+1))+
       ((Ĵ (N+1)).filter (λ n:ℕ ↦ |(n:ℝ)-x|<1)).card*U:=by
       rw[ἁ, ←  Ħ,Finset.sum_ite,Finset.sum_const_zero,
        ŵ,ķ,Ł]
   _ ≤ G*(2*(1+Ñ (N+1)))+2*U:=by
       gcongr
       ·exact aea m N hmN
       ·exact_mod_cast aa0
 have bc2:Ñ (4*x)=2*Ñ 2+L:=by
  rw[Ļ (by norm_num) Q.ne',show (4:ℝ)=2^2 by norm_num,ń]
  push_cast; ring
 have hA2:A ≤ 2*L:=by
  rw[as5,Ļ (by norm_num) Q.ne']; linarith
 have hB3:Ñ (N+1) ≤ 3*L:=by
  have:=ĥ (by positivity) (show (N:ℝ)+1 ≤ 4*x by linarith)
  linarith
 have hB0:0 ≤ Ñ (N+1):=ĵ (by linarith[(Ĝ N:(0:ℝ) ≤ N)])
 have hC3:Cc ≤ 3*L:=by
  have:=ĥ (by linarith) (show c+T ≤ 4*x by rw[Y]; linarith)
  linarith
 set r:=x/T with hr
 have hr0:0<r:=by positivity
 have hr1:1/2 ≤ r:=by rw[hr,Ĥ ua]; linarith
 have e1:W*(2/(1/L)*(1+2/(1/L)))=r*(4*Ù 1*L*(1+2*L)/Ñ 2):=by
  simp only[X,hr]; rw[hxc]; field_simp; ring
 have e2:G*(2*(1+Ñ (N+1)))=r*(48*Ù 1*A*(1+Ñ (N+1))):=by
  simp only[w6,hr]; field_simp; ring
 have b1:=ayg hL2 aay he he0
 have b2:=ayh (L:=L) (e:=Ù 1) (by linarith) he hA0.le hA2 hB0 hB3
 have b3:=ayi (L:=L) (by linarith) he he0 hpi Ŗ hA0.le hA2 x9 hC3
 have af9:2500*x*L^2/T=r*(2500*L^2):=by simp only[hr]; field_simp
 rw[af9]
 have ayk:0 ≤ L^2:=ĩ L
 have hrL:1/2*L^2 ≤ r*L^2:=ą hr1 ayk
 calc ‖∑' n,E n‖ ≤ ∑' n,b n+∑ n∈Ĵ (N+1),w n:=u5
  _ ≤ W*(2/(1/L)*(1+2/(1/L)))+(G*(2*(1+Ñ (N+1)))+2*U):=
      Ŝ hbt a07
  _ ≤ r*(60*L^2)+(r*(1200*L^2)+300*L^2):=by
      rw[e1,e2]
      exact Ŝ (î b1 hr0.le)
       (Ŝ (î b2 hr0.le) b3)
  _ ≤ r*(2500*L^2):=by linarith
end Á
namespace Ã
open Complex Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Real Interval
export Ê (Ń)
export Ê (𝓱)
export Ê (y0)
export Ê (𝓢)
export Ê (ἤ)
export Ê (ἅ)
export Ê (ἒ)
export Ê (wq)
export Ê (ᾖ)
export Ê (yj)
export Ê (ᾑ)
export Ê (𝓜)
export Ê (𝖖)
export Ê (zy)
export Ê (yr)
export Ê (vf)
export Ê (yk)
export Ê (ᾌ)
export Ê (𝓖)
export Ê (x3)
export Ê (Κ)
export Ê (x4)
export Ê (𝓰)
export Ê (Ώ)
export Ê (𝖙)
open scoped ArithmeticFunction.Moebius
open Metric
export Ê (ux)
export Ê (ᾕ)
export Ê (𝖏)
export Ç (ŕ)
export Ê (Ό)
export Ê (vv)
export Ê (𝓓)
export Ê (𝖓)
end Ã
namespace À
open Complex Set Filter Topology Metric
export Æ (𝓻)
export Æ (yb)
export Æ (wc)
lemma ah6 {f:ℂ→ℂ} (J:ç ℂ f) (H:∀ ρ,Õ f ρ≠⊤)
  {k:ℂ} (B:f k≠0) (S:Finset ℂ) (D:∀ ρ∈S,ρ∈Ò k (11/5))
  (A:∀ ρ∈Ò k (11/5),f ρ=0→ρ∈S)
  {M:ℝ} (E:1≤M) (j:∀ z∈sphere k (12/5),‖f z‖≤M*‖f k‖)
  {z:ℂ} (ñ:z∈Ò k 2) (G:f z≠0):
  ‖Ô f z-∑ ρ∈S,(Ï f ρ:ℂ)/(z-ρ)‖≤
   420*(Ñ M+(∑ ρ∈S,Ï f ρ)*Ñ 11+1):=by
 simpa using Æ.𝓵 J H zero_lt_one B S (by simpa using D) (by simpa using A) E (by simpa using j) (by simpa using ñ) G
end À
namespace Ã
open Complex Set Filter Topology Metric À
lemma acw {t:ℝ} (z:4 ≤ |t|):
  |t|/3 ≤ ‖Ð ((3/2:ℂ)+t *I)‖:=by
 set f:ℂ:=(3/2:ℂ)+t *I with k
 have q:f.re=3/2:=by simp[k]
 have x:f.im=t:=by simp[k]
 have j:f≠1:=by
  intro h; have:=ĸ im h; simp[k] at this; rw[this] at z; simp at z; linarith
 rw[ŕ j,ĉ]
 have B:|t| ≤ ‖f-1‖:=by
  have:=ň (f-1); simpa [x] using this
 have A:=ᾕ (s:=f) (by rw[q])
 calc |t|/3=|t| *(1/3):=by ring
  _ ≤ ‖f-1‖*‖Î f‖:=Ď B A (by norm_num) (ċ _)
lemma acx {t:ℝ} (O:4 ≤ |t|):
  ∀ z∈sphere ((3/2:ℂ)+t *I) (12/5),‖Ð z‖ ≤ 600*|t|^3:=by
 set D:ℂ:=(3/2:ℂ)+t *I with E
 have F:0< |t|:=by linarith
 intro z ñ
 rw[mem_sphere,Ņ] at ñ
 have H:|z.re-3/2| ≤ 12/5:=by
  have:=ϡ (z-D); simp[E] at this; rw[ñ] at this; exact this
 have P:|z.im-t| ≤ 12/5:=by
  have:=ň (z-D); simp[E] at this; rw[ñ] at this; exact this
 have J:=abs_le.mp H
 have g:|t|-12/5 ≤ |z.im|:=by
  have:=ἕ t z.im; rw[ὂ] at this; linarith
 have k:|z.im| ≤ |t|+12/5:=by
  have:=ἕ z.im t; linarith
 have G:z≠1:=by
  intro h; rw[h] at g; simp at g; linarith
 rw[ŕ G,ĉ]
 have C:=𝖙 (s:=z) (by linarith) (by linarith) (by linarith)
 have j:‖z-1‖ ≤ |t|+53/10:=by
  have:=Ἣ (z-1)
  have Q:|(z-1).re| ≤ 29/10:=by simp; rw[ö]; constructor <;> linarith
  have M:(z-1).im=z.im:=by simp
  rw[M] at this; linarith
 have L:|t|+53/10 ≤ 12/5*|t|:=by linarith
 have K:|t|+12/5 ≤ 12/5*|t|:=by linarith
 calc ‖z-1‖*‖Î z‖ ≤ (12/5*|t|)*(40*(12/5*|t|)^2):=by
       apply Ď (j.trans L) _ (ċ _) (by positivity)
       calc ‖Î z‖ ≤ 40*z.im^2:=C
        _ ≤ 40*(12/5*|t|)^2:=by
            have N:z.im^2 ≤ (12/5*|t|)^2:=by
             rw[ ←  é]; exact Ĉ (Ŕ _) (k.trans K) 2
            linarith
  _ ≤ 600*|t|^3:=by nlinarith[Ķ F 3]
export Ç (ᾷ)
def ὑ (t:ℝ):Set ℂ:=
 {ρ:ℂ | Î ρ=0∧ρ∈Ò ((3/2:ℂ)+t *I) (11/5)}
lemma Ľ (t:ℝ):(ὑ t).Finite:=by
 apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,s8⟩
 exact ⟨s8,h0⟩
lemma xv {t:ℝ} (c:4 ≤ |t|) {r:ℝ} (d:r ≤ 11/5):
  (1:ℂ)∉Ò ((3/2:ℂ)+t *I) r:=by
 intro h
 rw[Ἑ,Ņ] at h
 have:=ň (1-((3/2:ℂ)+t *I))
 simp at this; linarith
export Ç (zm)
lemma adg {t:ℝ} (B:4 ≤ |t|) {z:ℂ}
  (ñ:z∈Ò ((3/2:ℂ)+t *I) 2) (P:Î z≠0):
  ‖Ô Î z-∑ ρ∈(Ľ t).toFinset,
    (Ï Î ρ:ℂ)/(z-ρ)‖ ≤ 
   13100*Ñ (1800*t^2)+421:=by
 classical
 set A:ℂ:=(3/2:ℂ)+t *I with t9
 set S:=(Ľ t).toFinset with Y
 have V:0< |t|:=by linarith
 have G:z≠1:=λ h ↦ xv B (r:=2) (by norm_num) (h ▸ ñ)
 have Z:Ð z≠0:=by
  rw[ŕ G]; exact ὤ (İ.mpr G) P
 have E:|t|/3 ≤ ‖Ð A‖:=acw B
 have te:Ð A≠0:=by
  intro h; have h':=E; rw[h,Ἇ] at h'; linarith
 have W:∀ ρ∈S,ρ∈Ò A (11/5):=by
  intro ρ k; rw[Y,Ğ] at k; exact k.2
 have K:∀ ρ∈Ò A (11/5),Ð ρ=0 → ρ∈S:=by
  intro ρ k h0
  have J:ρ≠1:=λ h ↦ xv B ì (h ▸ k)
  rw[ŕ J] at h0
  rw[Y,Ğ]
  exact ⟨(𝔬.mp h0).resolve_left (İ.mpr J),k⟩
 have hX0:0 ≤ Ñ (1800*t^2):=
  ĵ (by nlinarith[é t,Ķ V 2])
 have hM:(1:ℝ) ≤ 1800*t^2:=by nlinarith[é t,Ķ V 2]
 have q:∀ w∈sphere A (12/5),‖Ð w‖ ≤ 1800*t^2*‖Ð A‖:=by
  intro w O
  refine (acx B w O).trans ?_
  have:600*|t|^3=1800*t^2*(|t|/3):=by rw[ ←  é t]; ring
  rw[this]
  exact î E (by positivity)
 have L:=ah6 Ξ ᾷ te S
  W K hM q ñ Z
 have D:∀ ρ∈S,Ï Ð ρ=Ï Î ρ:=by
  intro ρ k
  have J:ρ≠1:=λ h ↦ xv B ì (h ▸ W ρ k)
  unfold Ï; rw[Ό J]
 have U:∑ ρ∈S,Ï Ð ρ=∑ ρ∈S,Ï Î ρ:=
  û rfl D
 have N:∑ ρ∈S,((Ï Ð ρ:ℕ):ℂ)/(z-ρ)=
   ∑ ρ∈S,((Ï Î ρ:ℕ):ℂ)/(z-ρ):=
  û rfl (λ ρ k ↦ by rw[D ρ k])
 rw[N,U] at L
 have apb:((∑ ρ∈S,Ï Î ρ:ℕ):ℝ) ≤ 12*Ñ (1800*t^2):=by
  have this:∑ᶠ ρ∈ὑ t,(Ï Î ρ:ℝ) ≤ 
    12*Ñ (1800*t^2):=𝖓 B
  rw[Ϛ _ (Ľ t)] at this
  push_cast; exact this
 have Q:Î =ᶠ[𝓝 z] λ w ↦ Ð w/(w-1):=by
  filter_upwards[ᾁ.mem_nhds G] with w O
  have zu:w≠1:=O
  rw[ŕ zu,ῢ _ (İ.mpr zu)]
 have T:Ô Î z=Ô Ð z-1/(z-1):=by
  rw[(oz Q).self_of_nhds,
   tg (f:=Ð) (g:=λ w ↦ w-1) z Z
    (show z-1≠0 from İ.mpr G) (Ξ z) (by fun_prop)]
  congr 1
  simp[Ὑ]
 have H:‖1/(z-1)‖ ≤ 1:=by
  rw[ź,Č,ō (Ἧ.mpr (İ.mpr G))]
  rw[Ἑ,Ņ] at ñ
  have h1:=ň (z-A)
  have h2:=ň (z-1)
  simp[t9] at h1 h2
  have:=ἕ t z.im
  rw[ὂ] at h1
  linarith
 rw[T]
 have av8:=zm
 have ast:0 ≤ Ñ 11:=ĵ (by norm_num)
 calc ‖Ô Ð z-1/(z-1)-∑ ρ∈S,(Ï Î ρ:ℂ)/(z-ρ)‖
   = ‖(Ô Ð z-∑ ρ∈S,(Ï Î ρ:ℂ)/(z-ρ))
       - 1/(z-1)‖:=by ring_nf
  _ ≤ ‖Ô Ð z-∑ ρ∈S,(Ï Î ρ:ℂ)/(z-ρ)‖
       + ‖1/(z-1)‖:=Ũ _ _
  _ ≤ 420*(Ñ (1800*t^2)+(12*Ñ (1800*t^2))*(5/2)+1)+1:=by
      refine Ŝ (L.trans ?_) H
      gcongr
  _ ≤ 13100*Ñ (1800*t^2)+421:=by nlinarith
end Ã
namespace Í.zh
open Complex Set
open scoped Real
lemma u4 {s:ℂ} (W:-1<s.re) (X:s.re ≤ 0):
  Î s≠0:=by
 by_cases N:s=0
 ·rw[N,riemannZeta_zero]; norm_num
 set w:ℂ:=1-s with H
 have J:1 ≤ w.re:=by simp[H]; linarith
 have O:w.re<2:=by simp[H]; linarith
 have B:w≠1:=by intro h; apply N; rw[H] at h; linear_combination -h
 have A:∀ n:ℕ,w≠-n:=by
  intro n h
  have:=ĸ re h
  simp at this
  have:(0:ℝ) ≤ n:=Ĝ n
  linarith
 have D:=riemannZeta_one_sub A B
 rw[show 1-w=s by rw[H]; ring] at D
 rw[D]
 have V:Gamma w≠0:=Gamma_ne_zero A
 have ñ:Î w≠0:=ὅ J
 have S:(2*(π:ℂ))^(-w)≠0:=by
  apply (cpow_ne_zero_iff_of_exponent_ne_zero _).mpr
  ·have:(0:ℝ)<2*π:=by positivity
   exact_mod_cast this.ne'
  ·intro h
   have:=ĸ re h
   simp at this; linarith
 have T:Complex.cos (π*w/2)≠0:=by
  intro h
  rw[Complex.cos_eq_zero_iff] at h
  obtain ⟨k,M⟩:=h
  have j:w=2*k+1:=by
   have P:(π:ℂ)≠0:=by exact_mod_cast qd
   field_simp at M
   exact M
  have U:=ĸ re j
  have R:=ĸ im j
  simp at U R
  have K:k=0:=by
   have L:(0:ℝ) ≤ k:=by linarith
   have Q:(k:ℝ)<1/2:=by linarith
   have:(0:ℤ) ≤ k:=by exact_mod_cast L
   have:k<1:=by
    have:(k:ℝ)<1:=by linarith
    exact_mod_cast this
   omega
  apply B
  rw[j,K]; simp
 exact ὤ (ὤ (ὤ (ὤ two_ne_zero S) V) T) ñ
lemma afn (G:Finset ℝ) (T:ℝ):
  ∃ T'∈Icc T (T+1),∀ γ∈G,1/(2*((G.card:ℝ)+1)) ≤ |T'-γ|:=by
 by_contra A
 push Not at A
 set n:=G.card with W
 have H:(0:ℝ)<(n:ℝ)+1:=by positivity
 set ε:ℝ:=1/(2*((n:ℝ)+1)) with hε
 set t:ℕ → ℝ:=λ k ↦ T+k/((n:ℝ)+1) with J
 have L:∀ k∈Ĵ (n+1),t k∈Icc T (T+1):=by
  intro k j
  rw[ŏ] at j
  have P:(k:ℝ) ≤ n:=by exact_mod_cast 𝔴.mp j
  constructor
  ·simp only[J]; have:0 ≤ (k:ℝ)/((n:ℝ)+1):=by positivity
   linarith
  ·simp only[J]
   have:(k:ℝ)/((n:ℝ)+1) ≤ 1:=by rw[ō H]; linarith
   linarith
 have D:∀ k∈Ĵ (n+1),∃ γ∈G,|t k-γ|<ε:=
  λ k j ↦ A (t k) (L k j)
 choose! f hf using D
 obtain ⟨x,Q,y,V,Y,E⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to
  (s:=Ĵ (n+1)) (t:=G) (by simp[W]) (λ k j ↦ (hf k j).1)
 have K:=(hf x Q).2
 have X:=(hf y V).2
 rw[E] at K
 have B:|t x-t y|<2*ε:=by
  calc |t x-t y|=|(t x-f y)-(t y-f y)|:=by ring_nf
   _ ≤ |t x-f y|+|t y-f y|:=abs_sub _ _
   _<ε+ε:=add_lt_add K X
   _=2*ε:=by ring
 have O:t x-t y=((x:ℝ)-y)/((n:ℝ)+1):=by simp only[J]; ring
 have U:(1:ℝ) ≤ |(x:ℝ)-y|:=by
  rcases lt_or_gt_of_ne Y with h | h
  ·have:(x:ℝ)+1 ≤ y:=by exact_mod_cast h
   rw[ὂ,Ċ (by linarith)]; linarith
  ·have:(y:ℝ)+1 ≤ x:=by exact_mod_cast h
   rw[Ċ (by linarith)]; linarith
 rw[O,abs_div,Ċ H,hε] at B
 have:2*(1/(2*((n:ℝ)+1)))=1/((n:ℝ)+1):=by field_simp
 rw[this,div_lt_div_iff_of_pos_right H] at B
 linarith
end Í.zh
namespace Â
open Complex Set Filter Topology Metric
open scoped Real Interval
lemma aao {ρ:ℂ} (d:ρ≠1):Õ Î ρ≠⊤:=by
 rw[ ←  Ã.Ό d]
 exact Ã.ᾷ ρ
lemma Ű {ρ:ℂ} (d:ρ≠1) (C:Î ρ=0):
  1 ≤ Ï Î ρ:=by
 have B:=Ã.𝖏 d
 have z:= aao d
 have D:Õ Î ρ≠0:=by
  intro h
  rw[ώ] at h
  rcases h with h | h
  ·exact h B
  ·exact h C
 by_contra q
 push Not at q
 have:Ï Î ρ=0:=by omega
 apply D
 rw[ ←  lk z,this]; rfl
lemma agz {K:Set ℂ} (Z:Finset ℂ) (L:(1:ℂ)∉Z)
  (O:∀ ρ∈K,ρ≠1 → Î ρ=0 → ρ∈Z):
  ∃ G:ℂ → ℂ,ç ℂ G∧(∀ w∈K,G w≠0)∧
   ∀ s,s∉Z → s≠1 → Î s≠0 → 
    Ô Î s=∑ ρ∈Z,(Ï Î ρ:ℂ)/(s-ρ)
     - 1/(s-1)+Ô G s:=by
 classical
 obtain ⟨G,hG,W,H,-⟩:=À.yb Ξ
  Ã.ᾷ Z
 have M:∀ ρ∈Z,Ï Ð ρ=Ï Î ρ:=by
  intro ρ C
  have yd:ρ≠1:=λ h ↦ L (h ▸ C)
  unfold Ï; rw[Ã.Ό yd]
 set P:ℂ → ℂ:=λ w ↦ ∏ ρ∈Z,(w-ρ)^Ï Î ρ with T
 have k:∀ w,Ð w=P w*G w:=by
  intro w; rw[H w,T]; congr 1
  exact o6 rfl (λ ρ C ↦ by rw[M ρ C])
 refine ⟨G,hG, ?_, ?_⟩
 ·intro w Q B
  have ñ:Ð w=0:=by rw[k,B,ê]
  have A:w≠1:=by intro h; rw[h,riemannZeta₁_one] at ñ; exact one_ne_zero ñ
  rw[Ã.ŕ A] at ñ
  have zt:Î w=0:=(𝔬.mp ñ).resolve_left (İ.mpr A)
  exact W w (O w Q A zt) B
 ·intro s hsZ E U
  have q:Ð s≠0:=by
   rw[Ã.ŕ E]; exact ὤ (İ.mpr E) U
  have D:P s≠0:=λ B ↦ q (by rw[k,B,þ])
  have Y:G s≠0:=λ B ↦ q (by rw[k,B,ê])
  have R:Î =ᶠ[𝓝 s] λ w ↦ Ð w/(w-1):=by
   filter_upwards[ᾁ.mem_nhds E] with w Q
   have zu:w≠1:=Q
   rw[Ã.ŕ zu,ῢ _ (İ.mpr zu)]
  have V:Ô Î s=Ô Ð s-1/(s-1):=by
   rw[(oz R).self_of_nhds,
    tg (f:=Ð) (g:=λ w ↦ w-1) s q
     (show s-1≠0 from İ.mpr E) (Ξ s) (by fun_prop)]
   congr 1
   simp[Ὑ]
  have J:ë ℂ P s:=by simp only[T]; fun_prop
  have N:Ô Ð s=Ô P s+Ô G s:=by
   rw[show Ð=λ w ↦ P w*G w from funext k]
   exact tf s D Y J (hG s)
  have X:Ô P s=∑ ρ∈Z,(Ï Î ρ:ℂ)/(s-ρ):=by
   have te:∀ ρ∈Z,(s-ρ)^Ï Î ρ≠0:=
    λ ρ C ↦ (𝕬.mp D) ρ C
   rw[T,sj (f:=λ ρ w ↦ (w-ρ)^Ï Î ρ) te
    (λ ρ _ ↦ by fun_prop)]
   exact û rfl (λ ρ _ ↦ À.wc ρ s _)
  rw[V,N,X]; ring
noncomputable def ŷ (x:ℝ) (p:ℂ):ℂ → ℂ:=dslope (λ w:ℂ ↦ (x:ℂ)^w) p
lemma 𝓹 {x:ℝ} {p s:ℂ} (h:s≠p):ŷ x p s=((x:ℂ)^s-(x:ℂ)^p)/(s-p):=by
 unfold ŷ; rw[ti _ h,q8]
lemma z3 {x:ℝ} (j:0<x) (p:ℂ):ç ℂ (ŷ x p):=by
 have g:(x:ℂ)≠0:=by exact_mod_cast j.ne'
 have:à ℂ (ŷ x p) univ:=(differentiableOn_dslope 𝔨).mpr
  (λ z _ ↦ ((ū).const_cpow (Or.inl g)).differentiableWithinAt)
 exact λ z ↦ (this z (mem_univ z)).differentiableAt 𝔨
lemma ai3 {x:ℝ} {p s a:ℂ} (q:p≠0) (j:s≠p) (k:s≠0):
  -(a/(s-p))*((x:ℂ)^s/s)=
   (-(a*(x:ℂ)^p/p))/(s-p)+(a/p)/(s-0)-(a/p)*(ŷ x p s-ŷ x 0 s):=by
 rw[𝓹 j,𝓹 k,cpow_zero]
 have t:s-p≠0:=İ.mpr j
 field_simp
 ring
lemma aky {x:ℝ} (Φ:ℂ → ℂ) {s:ℂ} (j:s≠0):
  -Φ s*((x:ℂ)^s/s)=
   (-Φ 0)/(s-0)-dslope (λ w ↦ Φ w*(x:ℂ)^w) 0 s:=by
 rw[ti _ j,q8,cpow_zero]
 field_simp
 ring
lemma afo {x:ℝ} (j:Finset ℂ) (D:(0:ℂ)∉j) (a Φ:ℂ → ℂ) {s:ℂ}
  (G:s≠0) (E:s∉j):
  -(∑ p∈j,a p/(s-p)+Φ s)*((x:ℂ)^s/s)=
   (-(∑ p∈j,(a p/p)*(ŷ x p s-ŷ x 0 s))-
       dslope (λ w ↦ Φ w*(x:ℂ)^w) 0 s)+
    ∑ q∈insert 0 j,(if q=0 then (∑ p∈j,a p/p)-Φ 0
     else -(a q*(x:ℂ)^q/q))/(s-q):=by
 classical
 rw[έ D,ô rfl]
 have J:∀ q∈j,(if q=0 then (∑ p∈j,a p/p)-Φ 0 else -(a q*(x:ℂ)^q/q))
   / (s-q)=(-(a q*(x:ℂ)^q/q))/(s-q):=by
  intro q L
  rw[ã (fun (h:q=0)=>D (h ▸ L))]
 rw[û rfl J]
 have H:∀ p∈j,-(a p/(s-p))*((x:ℂ)^s/s)=
   (-(a p*(x:ℂ)^p/p))/(s-p)+(a p/p)/(s-0)-
    (a p/p)*(ŷ x p s-ŷ x 0 s):=by
  intro p A
  exact ai3 (fun (h:p=0)=>D (h ▸ A)) (fun (h:s=p)=>E (h ▸ A)) G
 have B:=aky (x:=x) Φ G
 have z:-(∑ p∈j,a p/(s-p))*((x:ℂ)^s/s)=
   ∑ p∈j,((-(a p*(x:ℂ)^p/p))/(s-p)+(a p/p)/(s-0)-
    (a p/p)*(ŷ x p s-ŷ x 0 s)):=by
  rw[neg_mul,Ἱ, ←  𝖈]
  apply û rfl
  intro p A
  rw[ ←  H p A]; ring
 have K:∑ p∈j,((-(a p*(x:ℂ)^p/p))/(s-p)+(a p/p)/(s-0)-
       (a p/p)*(ŷ x p s-ŷ x 0 s))=
   ∑ p∈j,(-(a p*(x:ℂ)^p/p))/(s-p)+(∑ p∈j,a p/p)/(s-0)-
    ∑ p∈j,(a p/p)*(ŷ x p s-ŷ x 0 s):=by
  rw[Ἡ,ἁ,ϸ]
 calc -(∑ p∈j,a p/(s-p)+Φ s)*((x:ℂ)^s/s)
   = -(∑ p∈j,a p/(s-p))*((x:ℂ)^s/s)+-Φ s*((x:ℂ)^s/s):=by ring
  _ = _:=by
      rw[z,K,B]
      have:((∑ p∈j,a p/p)-Φ 0)/(s-0)=
        (∑ p∈j,a p/p)/(s-0)+(-Φ 0)/(s-0):=by ring
      rw[this]; ring
end Â
namespace Â
open Complex Set Filter Topology Metric
open scoped Real Interval
export È (ἄ)
lemma ῴ {ρ:ℂ} (h:Î ρ=0) (d:-1<ρ.re):0<ρ.re:=by
 by_contra f
 exact Í.zh.u4 d (not_lt.mp f) h
lemma y4 {x:ℝ} (c:1<x):1<Á.ŭ x:=by
 unfold Á.ŭ
 have:=ϑ c
 have:0<1/Ñ x:=by positivity
 linarith
lemma ai4 {x L:ℝ} (hx:1<x) (z1:0<L) (Z:Finset ℂ)
  (Y:∀ ρ∈Z,Î ρ=0∧0<ρ.re∧|ρ.im|<L)
  (aot:∀ ρ,Î ρ=0 → 0<ρ.re → |ρ.im| ≤ L → ρ∈Z):
  Á.ϳ (λ s ↦ -Ô Î s*((x:ℂ)^s/s))
    (-1/2) (Á.ŭ x) (-L) L=
   2*π*I*((x:ℂ)-∑ ρ∈Z,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ
    - Ô Î 0):=by
 classical
 set c:=Á.ŭ x with hc
 have hc1:1<c:= y4 hx
 have tp:0<x:=by linarith
 set K:Set ℂ:=[[(-1/2:ℝ),c]] ×ℂ [[-L,L]] with hK
 have atz:∀ s:ℂ,s∈K↔-1/2 ≤ s.re∧s.re ≤ c∧-L ≤ s.im∧s.im ≤ L:=by
  intro s
  rw[hK,ė,Ā (by linarith),Ā (by linarith)]
  simp only[mem_Icc]; tauto
 have J:(1:ℂ)∉Z:=λ h ↦ se (Y 1 h).1
 have h0Z:(0:ℂ)∉Z:=λ h ↦ by have:=(Y 0 h).2.1; simp at this
 have hZK:∀ ρ∈K,ρ≠1 → Î ρ=0 → ρ∈Z:=by
  intro ρ s8 _ h0
  rw[atz] at s8
  exact aot ρ h0 (ῴ h0 (by linarith)) (abs_le.mpr ⟨s8.2.2.1,s8.2.2.2⟩)
 have h0K:(0:ℂ)∈K:=(atz 0).mpr
  ⟨by norm_num,by norm_num; linarith,by norm_num; linarith,by norm_num; linarith⟩
 obtain ⟨G,hG,hGK,a5e⟩:=agz Z J hZK
 set U:Set ℂ:={w | G w≠0} with hU
 have hUo:IsOpen U:=isOpen_ne_fun hG.continuous Χ
 have X:K ⊆ U:=λ w Q ↦ hGK w Q
 set Φ:ℂ → ℂ:=Ô G with hΦ
 have a5f:à ℂ Φ U:=λ w Q ↦ 
  (((hG.analyticAt w).deriv.differentiableAt).div (hG w) Q).differentiableWithinAt
 set E:Finset ℂ:=insert 1 Z with H
 set a:ℂ → ℂ:=λ p ↦ if p=1 then -1 else (Ï Î p:ℂ) with ha
 have N:(0:ℂ)∉E:=by
  rw[H,Ἰ,not_or]; exact ⟨zero_ne_one,h0Z⟩
 have a5g:∀ s∈K,s∉E → Î s≠0:=by
  intro s hs B h0
  rw[H,Ἰ,not_or] at B
  exact B.2 (hZK s hs B.1 h0)
 have hld:∀ s∈K,s∉E → Ô Î s=∑ p∈E,a p/(s-p)+Φ s:=by
  intro s hs B
  have zt:=a5g s hs B
  rw[H,Ἰ,not_or] at B
  rw[a5e s B.2 B.1 zt,H,έ J]
  have:∀ ρ∈Z,a ρ/(s-ρ)=(Ï Î ρ:ℂ)/(s-ρ):=by
   intro ρ s8
   simp only[ha,ã (fun (h:ρ=1)=>J (h ▸ s8))]
  rw[û rfl this]
  simp only[ha,ô rfl]
  ring
 set g:ℂ → ℂ:=λ s ↦ -(∑ p∈E,(a p/p)*(ŷ x p s-ŷ x 0 s))-
     dslope (λ w ↦ Φ w*(x:ℂ)^w) 0 s with hg
 have a5h:(x:ℂ)≠0:=by exact_mod_cast tp.ne'
 have hDd:à ℂ (dslope (λ w ↦ Φ w*(x:ℂ)^w) 0) U:=by
  have h0U:U∈𝓝 (0:ℂ):=hUo.mem_nhds (X h0K)
  apply (differentiableOn_dslope h0U).mpr
  intro w Q
  exact ((a5f w Q).differentiableAt (hUo.mem_nhds Q) |>.mul
   ((ū).const_cpow (Or.inl a5h))).differentiableWithinAt
 have hgd:à ℂ g K:=by
  intro w Q
  apply qr
  ·apply DifferentiableWithinAt.neg
   apply ὼ
   apply mj
   intro p _
   exact ((z3 tp p w).sub (z3 tp 0 w)).const_mul _
  ·exact ((hDd w (X Q)).differentiableAt (hUo.mem_nhds (X Q))).differentiableWithinAt
 set r:ℂ → ℂ:=λ q ↦ if q=0 then (∑ p∈E,a p/p)-Φ 0
     else -(a q*(x:ℂ)^q/q) with hr
 have ah5:=Á.w7
  (f:=λ s ↦ -Ô Î s*((x:ℂ)^s/s)) (g:=g)
  (a:=-1/2) (b:=c) (c:=-L) (d:=L) (insert 0 E) r
  (by
   intro p V
   rw[Ἰ] at V
   rcases V with rfl | V
   ·exact ⟨by norm_num,by norm_num; linarith,by norm_num; linarith,
     by norm_num; linarith⟩
   rw[H,Ἰ] at V
   rcases V with rfl | V
   ·exact ⟨by norm_num,by norm_num; linarith,by norm_num; linarith,
     by norm_num; linarith⟩
   ·obtain ⟨h0,tu,um⟩:=Y p V
    have h1:=ἄ h0
    have:=abs_lt.mp um
    exact ⟨by linarith,by linarith,this.1,this.2⟩)
  (hgd.continuousOn)
  (by
   intro s hs B
   rw[Ἰ,not_or] at B
   rw[hld s hs B.2]
   exact afo E N a Φ B.1 B.2)
 rw[Á.yl hgd,ϟ] at ah5
 rw[ah5]
 have hl0:Ô Î 0=-(∑ p∈E,a p/p)+Φ 0:=by
  rw[hld 0 h0K N]
  simp only[zero_sub,𝖇,𝖈]
 have a1a:∑ q∈insert 0 E,r q=
   ((∑ p∈E,a p/p)-Φ 0)+∑ q∈E,-(a q*(x:ℂ)^q/q):=by
  rw[έ N]
  simp only[hr,ô rfl]
  congr 1
  apply û rfl
  intro q hq
  rw[ã (fun (h:q=0)=>N (h ▸ hq))]
 have ayn:∑ q∈E,-(a q*(x:ℂ)^q/q)=
   (x:ℂ)-∑ ρ∈Z,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ:=by
  rw[H,έ J]
  simp only[ha,ô rfl,cpow_one]
  have:∀ ρ∈Z,-((if ρ=1 then (-1:ℂ) else (Ï Î ρ:ℂ))*
    (x:ℂ)^ρ/ρ)=-((Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ):=by
   intro ρ s8
   rw[ã (fun (h:ρ=1)=>J (h ▸ s8))]
  rw[û rfl this,𝖈]
  ring
 rw[a1a,ayn,hl0]
 ring
end Â
namespace Â
open Complex Set Filter Topology Metric Ã
open scoped Real Interval
lemma 𝔢 {x:ℝ} (F:1<x) {τ a b B:ℝ} (E:τ≠0) (A:a ≤ b) (C:0 ≤ B)
  (j:∀ σ∈Icc a b,‖Ô Î ((σ:ℂ)+τ*I)‖ ≤ B):
  ‖∫ σ:ℝ in a..b,-Ô Î ((σ:ℂ)+τ*I)*
      ((x:ℂ)^((σ:ℂ)+τ*I)/((σ:ℂ)+τ*I))‖ ≤ B*x^b/(|τ| *Ñ x):=by
 have k:0<x:=by linarith
 have H:0<Ñ x:=ϑ F
 have q:0< |τ|:=ῥ.mpr E
 calc _ ≤ ∫ σ in a..b,B*(x^σ/|τ|):=by
       apply 𝕿 A
       ·refine Û (λ σ hσ ↦ ?_)
        rw[ĉ,Τ]
        have G:=j σ ⟨hσ.1.le,hσ.2⟩
        have D:=Á.ᾘ k ((σ:ℂ)+τ*I) |τ| q (by
         have:=ň ((σ:ℂ)+τ*I); simpa using this)
        simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,
         Α,ŵ] at D
        exact Ď G D (ċ _) C
       ·exact (((Χ.rpow 𝕸 λ _ ↦ Or.inl k.ne').div_const
         _).const_mul B).intervalIntegrable _ _
  _ = B/|τ| *((x^b-x^a)/Ñ x):=by
      rw[ ←  Á.zg k (by linarith) a b,
        ←  ὥ]
      congr 1; funext σ; ring
  _ ≤ B*x^b/(|τ| *Ñ x):=by
      have:0 ≤ x^a:=by positivity
      rw[div_mul_div_comm]
      apply ř _ (by positivity)
      exact î (by linarith) C
lemma 𝖎 {t:ℝ} (d:4 ≤ |t|):
  ((∑ ρ∈(Ľ t).toFinset,Ï Î ρ:ℕ):ℝ) ≤ 
   12*Ñ (1800*t^2):=by
 have h:∑ᶠ ρ∈ὑ t,(Ï Î ρ:ℝ) ≤ 
   12*Ñ (1800*t^2):=𝖓 d
 rw[Ϛ _ (Ľ t)] at h
 push_cast; exact h
lemma xf {t:ℝ} (q:4 ≤ |t|) {s:ℂ}
  (A:s∈Ò ((3/2:ℂ)+t *I) 2) (B:Î s≠0) {δ:ℝ} (k:0<δ)
  (C:∀ ρ∈(Ľ t).toFinset,δ ≤ ‖s-ρ‖):
  ‖Ô Î s‖ ≤ 12*Ñ (1800*t^2)/δ+13100*Ñ (1800*t^2)
   + 421:=by
 have D:=adg q A B
 have j:‖∑ ρ∈(Ľ t).toFinset,
   (Ï Î ρ:ℂ)/(s-ρ)‖ ≤ 12*Ñ (1800*t^2)/δ:=by
  calc _ ≤ ∑ ρ∈(Ľ t).toFinset,‖(Ï Î ρ:ℂ)/(s-ρ)‖:=
        ŀ _ _
   _ ≤ ∑ ρ∈(Ľ t).toFinset,(Ï Î ρ:ℝ)/δ:=by
       apply đ
       intro ρ s8
       rw[ź,ὴ]
       exact Ş (Ĝ _) k (C ρ s8)
   _ = ((∑ ρ∈(Ľ t).toFinset,Ï Î ρ:ℕ):ℝ)/δ:=by
       rw[ ←  ϸ]; push_cast; rfl
   _ ≤ 12*Ñ (1800*t^2)/δ:=
       ř (𝖎 q) k.le
 calc ‖Ô Î s‖ ≤ ‖Ô Î s-∑ ρ∈(Ľ t).toFinset,
       (Ï Î ρ:ℂ)/(s-ρ)‖+‖∑ ρ∈(Ľ t).toFinset,
       (Ï Î ρ:ℂ)/(s-ρ)‖:=norm_le_norm_sub_add _ _
  _ ≤ _:=by linarith
lemma 𝓽 {t:ℝ} {ρ:ℂ} (g:ρ∈ὑ t):0<ρ.re∧ρ.re<1:=by
 obtain ⟨d,f⟩:=g
 rw[Ἑ,Ņ] at f
 have:=ϡ (ρ-((3/2:ℂ)+t *I))
 simp at this
 have j:=(abs_le.mp (this.trans f)).1
 exact ⟨ῴ d (by linarith),ἄ d⟩
lemma ag0 {t:ℝ} {ρ:ℂ} (c:ρ∈ὑ t):|ρ.im-t| ≤ 11/5:=by
 obtain ⟨-,d⟩:=c
 rw[Ἑ,Ņ] at d
 have:=ň (ρ-((3/2:ℂ)+t *I))
 simp at this
 linarith
lemma afp {t:ℝ} (q:4 ≤ |t|):
  ‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ 
   24*Ñ (1800*t^2)+13100*Ñ (1800*t^2)+421:=by
 set s:ℂ:=((-1/2:ℝ):ℂ)+t *I with d
 have j:s∈Ò ((3/2:ℂ)+t *I) 2:=by
  rw[Ἑ,Ņ,d]
  have:((-1/2:ℝ):ℂ)+t *I-((3/2:ℂ)+t *I)=-2:=by push_cast; ring
  rw[this]; simp
 have k:Î s≠0:=
  Í.zh.u4 (by simp[d]; norm_num) (by simp[d]; norm_num)
 have h:=xf q j k (δ:=1/2) (by norm_num) (by
  intro ρ s8
  rw[Ğ] at s8
  have A:=(𝓽 s8).1
  have:=ϡ (s-ρ)
  have e:(s-ρ).re=-1/2-ρ.re:=by simp[d]
  rw[e,Ϟ (by linarith)] at this
  linarith)
 have e:12*Ñ (1800*t^2)/(1/2)=24*Ñ (1800*t^2):=by ring
 linarith
lemma afq:∃ uh:ℝ,0 ≤ uh∧∀ t∈Icc (-4:ℝ) 4,
  ‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ uh:=by
 have F:è (λ t:ℝ ↦ ‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖)
   (Icc (-4) 4):=by
  intro t _
  apply 𝕰
  apply ContinuousAt.norm
  set s:ℂ:=((-1/2:ℝ):ℂ)+t *I with g
  have E:s≠1:=by intro h; have:=ĸ re h; simp[g] at this; norm_num at this
  have k:Î s≠0:=
   Í.zh.u4 (by simp[g]; norm_num)
    (by simp[g]; norm_num)
  have hA:=𝖏 E
  have B:ContinuousAt (λ z ↦ deriv Î z/Î z) s:=
   hA.deriv.continuousAt.div hA.continuousAt k
  exact B.comp (f:=λ t:ℝ ↦ ((-1/2:ℝ):ℂ)+t *I) (by fun_prop)
 obtain ⟨K,D⟩:=isCompact_Icc.exists_bound_of_continuousOn F
 refine ⟨max K 0,ļ _ _,λ t j ↦ ?_⟩
 have:=D t j
 rw[norm_norm] at this
 exact this.trans (ğ _ _)
lemma ak0 {x j D:ℝ} (U:1<x) (H:0 ≤ j) (G:0 ≤ D)
  (A:∀ t∈Icc (-j) j,‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ D):
  ‖∫ t:ℝ in (-j)..j,-Ô Î (((-1/2:ℝ):ℂ)+t *I)*
      ((x:ℂ)^(((-1/2:ℝ):ℂ)+t *I)/(((-1/2:ℝ):ℂ)+t *I))‖ ≤ 
   4*D*x^(-1/2:ℝ)*(Ñ (1/2+j)-Ñ (1/2)):=by
 have Q:0<x:=by linarith
 set K:ℝ:=2*D*x^(-1/2:ℝ) with M
 have S:0 ≤ K:=by positivity
 set g:ℝ → ℝ:=λ t ↦ K/(1/2+|t|) with J
 have hgc:â g:=by
  apply Continuous.div Χ (by fun_prop)
  intro t; positivity
 have N:∀ t∈Icc (-j) j,‖-Ô Î (((-1/2:ℝ):ℂ)+t *I)*
   ((x:ℂ)^(((-1/2:ℝ):ℂ)+t *I)/(((-1/2:ℝ):ℂ)+t *I))‖ ≤ g t:=by
  intro t q
  rw[ĉ,Τ]
  have E:=ϡ (((-1/2:ℝ):ℂ)+t *I)
  have R:=ň (((-1/2:ℝ):ℂ)+t *I)
  simp at E R
  have L:=Á.ᾘ Q (((-1/2:ℝ):ℂ)+t *I)
   ((1/2+|t|)/2) (by positivity) (by norm_num at E ⊢; linarith)
  simp only[add_re,ð,mul_re,I_re,ê,ā,I_im,ĝ,Α,
   ŵ] at L
  calc _ ≤ D*(x^(-1/2:ℝ)/((1/2+|t|)/2)):=
        Ď (A t q) L (ċ _) G
   _=g t:=by simp only[J,M]; field_simp
 have F:∫ t in (-j)..j,g t=2*(K*(Ñ (1/2+j)-Ñ (1/2))):=by
  rw[ ←  gz (b:=0) (hgc.intervalIntegrable _ _)
   (hgc.intervalIntegrable _ _)]
  have E:= oc (a:=0) (b:=j) g
  simp only[𝕶] at E
  rw[ ←  E]
  have O:∫ t in (0:ℝ)..j,g (-t)=∫ t in (0:ℝ)..j,K/(1/2+t):=by
   apply 𝕷
   intro t q
   rw[Ā H] at q
   simp only[J,ſ,ġ q.1]
  have P:∫ t in (0:ℝ)..j,g t=∫ t in (0:ℝ)..j,K/(1/2+t):=by
   apply 𝕷
   intro t q
   rw[Ā H] at q
   simp only[J,ġ q.1]
  rw[O,P,Á.ym (by norm_num) H]
  ring
 calc _ ≤ ∫ t in (-j)..j,g t:=by
       apply 𝕿 (by linarith)
       ·exact Û (λ t q ↦ N t ⟨q.1.le,q.2⟩)
       ·exact hgc.intervalIntegrable _ _
  _ = 4*D*x^(-1/2:ℝ)*(Ñ (1/2+j)-Ñ (1/2)):=by
      rw[F,M]; ring
lemma ar3 {x f:ℝ} (q:1<x):
  ∫ t : ℝ in (-f)..f,-Ô Î ((Á.ŭ x:ℂ)+t *I)*
      ((x:ℂ)^((Á.ŭ x:ℂ)+t *I)/
       ((Á.ŭ x:ℂ)+t *I))=
   ∫ t:ℝ in (-f)..f,ý (λ n ↦ (ph n:ℂ))
    ((Á.ŭ x:ℂ)+t *I)*
    ((x:ℂ)^((Á.ŭ x:ℂ)+t *I)/
     ((Á.ŭ x:ℂ)+t *I)):=by
 apply 𝕷
 intro t _
 have u:= y4 q
 have j:1<((Á.ŭ x:ℂ)+t *I).re:=by simp; linarith
 simp only
 rw[ka j,Ὑ,ᾧ]
end Â
namespace Â
open Complex Set Filter Topology Metric Ã
open scoped Real Interval
lemma afr (t:ℝ):
  ((Ľ t).toFinset.card:ℝ) ≤ 
   ((∑ ρ∈(Ľ t).toFinset,Ï Î ρ:ℕ):ℝ):=by
 have:(Ľ t).toFinset.card ≤ 
   ∑ ρ∈(Ľ t).toFinset,Ï Î ρ:=by
  rw[Finset.card_eq_sum_ones]
  apply đ
  intro ρ s8
  rw[Ğ] at s8
  have g:=s8.1
  have j:ρ≠1:=λ h ↦ se (h ▸ g)
  exact Ű j g
 exact_mod_cast this
lemma 𝖞 {ρ:ℂ} {t:ℝ} (c:Î ρ=0) (j:0<ρ.re) (A:ρ.re<1)
  (k:|ρ.im-t| ≤ 1/2):ρ∈ὑ t:=by
 refine ⟨c, ?_⟩
 rw[Ἑ,Ņ]
 have d:‖ρ-((3/2:ℂ)+t *I)‖^2=(ρ.re-3/2)^2+(ρ.im-t)^2:=by
  rw[Complex.sq_norm,Ή]; simp; ring
 have D:(ρ.re-3/2)^2 ≤ 9/4:=by nlinarith
 have B:(ρ.im-t)^2 ≤ 1/4:=by
  rw[ ←  é]; nlinarith[Ŕ (ρ.im-t)]
 nlinarith[ċ (ρ-((3/2:ℂ)+t *I))]
def ἣ (T:ℝ):Set ℂ:=
 {ρ:ℂ | Î ρ=0∧0<ρ.re∧T-3 ≤ |ρ.im|∧|ρ.im| ≤ T+4}
lemma 𝖔 (T:ℝ):(ἣ T).Finite:=by
 apply ((Ü (0:ℂ) (T+5)).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,tu,-,um⟩
 refine ⟨?_,h0⟩
 rw[Ἑ,Ί]
 have c:=ἄ h0
 have:=Ἣ ρ
 rw[Ċ tu] at this
 linarith
lemma ayp {T:ℝ} (hT:10 ≤ T):
  ((𝖔 T).toFinset.card:ℝ) ≤ 192*Ñ (1800*(T+4)^2):=by
 classical
 set q:ℕ → ℝ:=λ k ↦ T-3+k with z
 set C:Finset ℂ:=(Ĵ 8).biUnion
  (λ k ↦ (Ľ (q k)).toFinset ∪ (Ľ (-(q k))).toFinset) with V
 have X:(𝖔 T).toFinset ⊆ C:=by
  intro ρ s8
  rw[Ğ] at s8
  obtain ⟨J,R,x8,hu2⟩:=s8
  have O:=ἄ J
  set u:=|ρ.im| with Q
  set v:=u-(T-3)+1/2 with hv
  have G:0 ≤ v:=by linarith
  set k:=⌊v⌋₊ with E
  have x1:(k:ℝ) ≤ v:=ὦ G
  have hk2:v<k+1:=ᾨ v
  have K:k<8:=by
   have:v<8:=by linarith
   exact (Nat.floor_lt G).mpr (by exact_mod_cast this)
  have D:|u-q k| ≤ 1/2:=by
   simp only[z]; rw[ö]; constructor <;> linarith
  rw[V,𝕽]
  refine ⟨k,ŏ.mpr K, ?_⟩
  rw[p0,Ğ,Ğ]
  rcases ų 0 ρ.im with H | H
  ·left
   apply 𝖞 J R O
   rw[Q,ġ H] at D; exact D
  ·right
   apply 𝖞 J R O
   rw[Q,Ϟ H] at D
   rw[show ρ.im- -q k=-(-ρ.im-q k) by ring,ſ]; exact D
 have S:∀ k∈Ĵ 8,∀ t:ℝ,|t|=q k → 
   ((Ľ t).toFinset.card:ℝ) ≤ 12*Ñ (1800*(T+4)^2):=by
  intro k E t P
  have Z:(k:ℝ) ≤ 7:=by
   have:=ŏ.mp E; exact_mod_cast 𝔴.mp this
  have beu:7 ≤ q k:=by simp only[z]; have:(0:ℝ) ≤ k:=Ĝ k; linarith
  have M:4 ≤ |t|:=by rw[P]; linarith
  refine (afr t).trans ((𝖎 M).trans ?_)
  have:1800*t^2 ≤ 1800*(T+4)^2:=by
   have Y:t^2=(q k)^2:=by rw[ ←  é,P]
   have h2:q k ≤ T+4:=by simp only[z]; linarith
   rw[Y]; nlinarith
  have W:0<1800*t^2:=by
   have h:0< |t|:=by linarith
   have:0<t^2:=by rw[ ←  é]; exact Ķ h 2
   linarith
  have:=ĥ W this
  linarith
 calc ((𝖔 T).toFinset.card:ℝ) ≤ (C.card:ℝ):=by
       exact_mod_cast Ž X
  _ ≤ ∑ k∈Ĵ 8,(((Ľ (q k)).toFinset ∪
        (Ľ (-(q k))).toFinset).card:ℝ):=by
      rw[V]; exact_mod_cast 𝔥
  _ ≤ ∑ k∈Ĵ 8,(24*Ñ (1800*(T+4)^2)):=by
      apply đ
      intro k E
      have hA:=S k E (q k) (Ċ (by simp only[z]; have:(0:ℝ) ≤ k:=Ĝ k; linarith))
      have hB:=S k E (-(q k)) (by rw[ſ]; exact Ċ (by simp only[z]; have:(0:ℝ) ≤ k:=Ĝ k; linarith))
      have:=r8 (Ľ (q k)).toFinset (Ľ (-(q k))).toFinset
      have:(((Ľ (q k)).toFinset ∪ (Ľ (-(q k))).toFinset).card:ℝ) ≤ 
        ((Ľ (q k)).toFinset.card:ℝ)+((Ľ (-(q k))).toFinset.card:ℝ):=by
       exact_mod_cast this
      linarith
  _=192*Ñ (1800*(T+4)^2):=by simp; ring
lemma aqs {T:ℝ} (D:10 ≤ T):∃ j∈Icc T (T+1),∀ ρ∈ἣ T,
  1/(2*(192*Ñ (1800*(T+4)^2)+1)) ≤ abs (j-|ρ.im|):=by
 classical
 set G:Finset ℝ:=(𝖔 T).toFinset.image (λ ρ ↦ |ρ.im|) with H
 obtain ⟨j,C,k⟩:=Í.zh.afn G T
 refine ⟨j,C,λ ρ A ↦ ?_⟩
 have B:|ρ.im|∈G:=Ŧ.mpr ⟨ρ,(Ğ _).mpr A,rfl⟩
 refine ī ?_ (k _ B)
 have E:(G.card:ℝ) ≤ 192*Ñ (1800*(T+4)^2):=by
  refine ī ?_ (ayp D)
  exact_mod_cast Finset.card_image_le
 apply Ἴ (by positivity)
 linarith
lemma ah7 {T k t:ℝ} (j:k∈Icc T (T+1)) (q:|t|=k) {ρ:ℂ}
  (d:ρ∈ὑ t):ρ∈ἣ T:=by
 have p:=ag0 d
 have o:=(𝓽 d).1
 refine ⟨d.1,o, ?_, ?_⟩
 ·have:=ἕ t ρ.im
  rw[ὂ] at p
  linarith[j.1]
 ·have:=ἕ ρ.im t
  linarith[j.2]
lemma acy {T T' δ:ℝ} (P:10 ≤ T) (B:T'∈Icc T (T+1)) (H:0<δ)
  (F:∀ ρ∈ἣ T,δ ≤ abs (T'-|ρ.im|)) {τ:ℝ} (A:|τ|=T') {σ:ℝ}
  (M:-1/2 ≤ σ) (L:σ ≤ 7/2):
  ‖Ô Î ((σ:ℂ)+τ*I)‖ ≤ 
   12*Ñ (1800*τ^2)/δ+13100*Ñ (1800*τ^2)+421:=by
 have q:4 ≤ |τ|:=by rw[A]; linarith[B.1]
 set s:ℂ:=(σ:ℂ)+τ*I with C
 have j:s∈Ò ((3/2:ℂ)+τ*I) 2:=by
  rw[Ἑ,Ņ]
  have:s-((3/2:ℂ)+τ*I)=((σ-3/2:ℝ):ℂ):=by rw[C]; push_cast; ring
  rw[this,Ĺ,Ě,ö]; constructor <;> linarith
 have D:∀ ρ∈ὑ τ,δ ≤ ‖s-ρ‖:=by
  intro ρ k
  have K:=ah7 B A k
  have Q:=F ρ K
  have O:=ň (s-ρ)
  have e:(s-ρ).im=τ-ρ.im:=by simp[C]
  rw[e] at O
  have N:=abs_abs_sub_abs_le_abs_sub τ ρ.im
  rw[A] at N
  linarith
 have E:Î s≠0:=by
  intro J
  have G:s∈ὑ τ:=⟨J,í (by norm_num) j⟩
  have:=D s G
  rw[Α,Ἇ] at this
  linarith
 exact xf q j E H (λ ρ k ↦ D ρ ((Ğ _).mp k))
lemma alv {x T:ℝ} (U:1<x) (Y:10 ≤ T) (D:Finset ℂ)
  (O:∀ ρ∈D,Î ρ=0∧0<ρ.re∧T< |ρ.im|∧|ρ.im| ≤ T+1):
  ‖∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   24*Ñ (1800*(T+1/2)^2)*x/T:=by
 classical
 have P:0<x:=by linarith
 set A:=(Ľ (T+1/2)).toFinset
 set B:=(Ľ (-(T+1/2))).toFinset
 have E:D ⊆ A ∪ B:=by
  intro ρ s8
  obtain ⟨j,J,k,N⟩:=O ρ s8
  have z:=ἄ j
  rw[p0,Ğ,Ğ]
  rcases ų 0 ρ.im with H | H
  ·left; apply 𝖞 j J z
   rw[ġ H] at k N; rw[ö]; constructor <;> linarith
  ·right; apply 𝖞 j J z
   rw[Ϟ H] at k N; rw[ö]; constructor <;> linarith
 have Q:∀ ρ∈D,‖(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   (Ï Î ρ:ℝ)*(x/T):=by
  intro ρ s8
  obtain ⟨j,J,k,-⟩:=O ρ s8
  have z:=ἄ j
  rw[ź,ĉ,ὴ,ῠ P,
   Ὢ]
  apply î _ (Ĝ _)
  have L:x^ρ.re ≤ x:=by
   calc x^ρ.re ≤ x^(1:ℝ):=ĺ U.le z.le
    _=x:=Ϸ x
  have W:T ≤ ‖ρ‖:=by have:=ň ρ; linarith
  exact su P.le L (by linarith) W
 have V:=𝖎 (t:=T+1/2) (by rw[Ċ (by linarith)]; linarith)
 have K:=𝖎 (t:=-(T+1/2)) (by rw[ſ,Ċ (by linarith)]; linarith)
 rw[neg_sq] at K
 have G:((∑ ρ∈D,Ï Î ρ:ℕ):ℝ) ≤ 
   24*Ñ (1800*(T+1/2)^2):=by
  have k:∑ ρ∈D,Ï Î ρ ≤ 
    ∑ ρ∈A ∪ B,Ï Î ρ:=
   Ŷ E (λ _ _ _ ↦ ῑ _)
  have N:=Finset.sum_union_inter (s₁:=A) (s₂:=B) (f:=λ ρ ↦ Ï Î ρ)
  have X:∑ ρ∈A ∪ B,Ï Î ρ ≤ 
    ∑ ρ∈A,Ï Î ρ+∑ ρ∈B,Ï Î ρ:=by
   omega
  have Z:((∑ ρ∈D,Ï Î ρ:ℕ):ℝ) ≤ 
    ((∑ ρ∈A,Ï Î ρ:ℕ):ℝ)+
     ((∑ ρ∈B,Ï Î ρ:ℕ):ℝ):=by
   exact_mod_cast k.trans X
  linarith
 calc ‖∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖
    ≤  ∑ ρ∈D,‖(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖:=ŀ _ _
  _ ≤ ∑ ρ∈D,(Ï Î ρ:ℝ)*(x/T):=đ Q
  _ = ((∑ ρ∈D,Ï Î ρ:ℕ):ℝ)*(x/T):=by
      rw[ ←  Ἱ]; push_cast; rfl
  _ ≤ 24*Ñ (1800*(T+1/2)^2)*(x/T):=
      ą G (by positivity)
  _=24*Ñ (1800*(T+1/2)^2)*x/T:=by ring
end Â
namespace Â
open Complex Set Filter Topology Metric Ã
open scoped Real Interval
def a5j (T:ℝ):Set ℂ:={ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}
lemma Ÿ (T:ℝ):(a5j T).Finite:=by
 apply ((Ü (0:ℂ) (T+1)).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,tu,um⟩
 refine ⟨?_,h0⟩
 rw[Ἑ,Ί]
 have c:=ἄ h0
 have:=Ἣ ρ
 rw[Ċ tu] at this
 linarith
lemma afs {x:ℝ} (q:1 ≤ x) (F:Finset ℂ)
  (j:∀ ρ∈F,Î ρ=0∧0<ρ.re):
  ‖∑ ρ∈F,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   x*∑ ρ∈F,(Ï Î ρ:ℝ)/‖ρ‖:=by
 have k:0<x:=by linarith
 refine (ŀ _ _).trans ?_
 rw[Ħ]
 apply đ
 intro ρ s8
 obtain ⟨z,d⟩:=j ρ s8
 have A:=ἄ z
 rw[ź,ĉ,ὴ,ῠ k]
 have B:x^ρ.re ≤ x:=by
  calc x^ρ.re ≤ x^(1:ℝ):=ĺ q A.le
   _=x:=Ϸ x
 have C:0<‖ρ‖:=Ἧ.mpr (λ h ↦ by rw[h] at d; simp at d)
 calc (Ï Î ρ:ℝ)*x^ρ.re/‖ρ‖
    ≤  (Ï Î ρ:ℝ)*x/‖ρ‖:=by gcongr
  _=x*((Ï Î ρ:ℝ)/‖ρ‖):=by ring
lemma 𝓧 {x:ℝ} (d:10 ≤ x):2 ≤ Ñ x:=by
 rw[Ὣ (by linarith)]
 have f:=ὣ
 have:Ù 2=Ù 1*Ù 1:=by rw[ ←  Į]; norm_num
 rw[this]
 have c:=ĳ 1
 nlinarith
lemma ᾍ {x y:ℝ} (d:10 ≤ x) (z:1 ≤ y) (f:y ≤ 2*x):
  Ñ (1800*y^2) ≤ 7*Ñ x:=by
 have q:=𝓧 d
 have B:Ñ (1800*y^2) ≤ Ñ (7200*x^2):=
  ĥ (by positivity) (by nlinarith)
 have A:Ñ (7200*x^2)=Ñ 7200+2*Ñ x:=by
  rw[Ļ (by norm_num) (by positivity),ń]; push_cast; ring
 have k:Ñ 7200<9:=by
  rw[m6 (by norm_num)]
  have j:=ᾢ
  have:Ù 9=Ù 1^9:=by rw[ ←  Ο]; norm_num
  rw[this]
  have:(2.7182818283:ℝ)^9 ≤ Ù 1^9:=Ĉ (by norm_num) j.le 9
  have:(7200:ℝ)<(2.7182818283:ℝ)^9:=by norm_num
  linarith
 linarith
lemma ag2:Ñ 5<2:=by
 rw[m6 (by norm_num)]
 have c:=ᾢ
 have:Ù 2=Ù 1*Ù 1:=by rw[ ←  Į]; norm_num
 rw[this]; nlinarith
lemma ak2 {x:ℝ} (j:1<x):
  x^Á.ŭ x=Ù 1*x:=by
 have c:0<x:=by linarith
 have q:0<Ñ x:=ϑ j
 unfold Á.ŭ
 rw[ἂ c,Ᾱ,ĝ,ῄ q.ne',Į,
  ϛ c]; ring
set_option maxHeartbeats 4000000 in
lemma a1c {uh:ℝ} (aa9:0 ≤ uh)
  (ak3:∀ t∈Icc (-4:ℝ) 4,‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ uh)
  {x T:ℝ} (hx:2 ≤ x) (hT:10 ≤ T) (hTx:T ≤ x):
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ ρ∈(Ÿ T).toFinset,
      (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   (2700000+8*uh+7*‖Ô Î 0‖)*x*Ñ x^2/T:=by
 classical
 have aov:10 ≤ x:=ī hT hTx
 have x2:1<x:=by linarith
 have tp:0<x:=by linarith
 set G:=Ñ x with ayq
 have ajg:2 ≤ G:=𝓧 aov
 have ua:0<T:=by linarith
 set Q:ℝ:=x*G^2/T with hQ
 have hxT:1 ≤ x/T:=by rw[Ĥ ua]; linarith
 have bc4:(4:ℝ) ≤ G^2:=by
  rw[sq]; exact ī (by norm_num) (Ď ajg ajg (by norm_num) (by linarith))
 have aqt:2*G ≤ G^2:=by
  rw[sq]; exact ą ajg (by linarith)
 have hQ1:G^2 ≤ Q:=by
  rw[hQ,Ŵ x,Ὢ]
  have:=î hxT (ĩ G)
  linarith
 have hQ4:4 ≤ Q:=by linarith
 obtain ⟨A,ak4,xp⟩:=aqs hT
 set ar4:=Ñ (1800*(T+4)^2) with bc5
 have bav:0 ≤ ar4:=ĵ (by
  have:(1:ℝ) ≤ (T+4)^2:=Β (by linarith)
  linarith)
 set δ0:ℝ:=1/(2*(192*ar4+1)) with ahu
 have ab0:0<δ0:=by positivity
 have ar5:T ≤ A:=ak4.1
 have bev:A ≤ T+1:=ak4.2
 have U:0<A:=by linarith
 set c:=Á.ŭ x with hc
 have hc1:1<c:= y4 x2
 have hc2:c ≤ 3/2:=by
  rw[hc]; unfold Á.ŭ
  rw[ ←  ayq]
  have:1/G ≤ 1/2:=Ἴ (by norm_num) ajg
  linarith
 set Z':=(Ÿ A).toFinset with Y
 have a1d:∀ ρ:ℂ,Î ρ=0 → 0<ρ.re → |ρ.im|≠A:=by
  intro ρ V tu heq
  have hW:ρ∈ἣ T:=⟨V,tu,by linarith,by linarith⟩
  have:=xp ρ hW
  rw[heq,Α,abs_zero] at this
  linarith
 have akz:∀ ρ∈Z',Î ρ=0∧0<ρ.re∧|ρ.im|<A:=by
  intro ρ s8
  rw[Y,Ğ] at s8
  exact ⟨s8.1,s8.2.1,lt_of_le_of_ne s8.2.2 (a1d ρ s8.1 s8.2.1)⟩
 have aot:∀ ρ,Î ρ=0 → 0<ρ.re → |ρ.im| ≤ A → ρ∈Z':=by
  intro ρ V tu um
  rw[Y,Ğ]; exact ⟨V,tu,um⟩
 have acp:=ai4 x2 U Z' akz aot
 simp only[Á.ϳ] at acp
 set K:=∫ σ:ℝ in (-1/2)..c,-Ô Î ((σ:ℂ)+((-A:ℝ):ℂ)*I)*
     ((x:ℂ)^((σ:ℂ)+((-A:ℝ):ℂ)*I)/((σ:ℂ)+((-A:ℝ):ℂ)*I)) with bew
 set O:=∫ σ:ℝ in (-1/2)..c,-Ô Î ((σ:ℂ)+(A:ℂ)*I)*
     ((x:ℂ)^((σ:ℂ)+(A:ℂ)*I)/((σ:ℂ)+(A:ℂ)*I)) with bex
 set R:=∫ t:ℝ in (-A)..A,-Ô Î ((c:ℂ)+t *I)*
     ((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)) with hR
 set Lf:=∫ t:ℝ in (-A)..A,-Ô Î (((-1/2:ℝ):ℂ)+t *I)*
     ((x:ℂ)^(((-1/2:ℝ):ℂ)+t *I)/(((-1/2:ℝ):ℂ)+t *I)) with hLf
 set J:=Ô Î 0 with bc6
 set Sz:=∑ ρ∈Z',(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ with hSz
 have abd:2*(π:ℂ)*(((Ö x:ℝ):ℂ)-(x:ℂ)+Sz)=
   -(R-2*π*((Ö x:ℝ):ℂ))-2*π*J+I*K-I*O+Lf:=by
  linear_combination (-I)*acp+(R-Lf-2*π*((x:ℂ)-Sz-J))*I_mul_I
 have hL':Ñ (1800*A^2) ≤ 7*G:=ᾍ aov (by linarith) (by linarith)
 have bey:0 ≤ Ñ (1800*A^2):=ĵ (by
  have:(1:ℝ) ≤ A^2:=Β (by linarith)
  linarith)
 have bax:ar4 ≤ 7*G:=ᾍ aov (by linarith) (by linarith)
 have ayr:1/δ0 ≤ 2690*G:=by
  rw[ahu,one_div_one_div]; linarith
 set Bh:ℝ:=12*Ñ (1800*A^2)/δ0+13100*Ñ (1800*A^2)+421
  with hBh
 have ays:0 ≤ Bh:=by positivity
 have ayt:Bh ≤ 320000*G^2:=by
  have h1:12*Ñ (1800*A^2)/δ0 ≤ 12*(7*G)*(2690*G):=by
   rw[ᾮ]
   apply Ď (by linarith) ayr (by positivity) (by positivity)
  rw[hBh]; linarith
 have ayu:∀ τ:ℝ,|τ|=A → ∀ σ∈Icc (-1/2:ℝ) c,
   ‖Ô Î ((σ:ℂ)+τ*I)‖ ≤ Bh:=by
  intro τ u0 σ hσ
  have:=acy hT ak4 ab0 xp u0 hσ.1 (by linarith[hσ.2])
  have e:τ^2=A^2:=by rw[ ←  é,u0]
  rw[e] at this; exact this
 have hxc:x^c ≤ 3*x:=by
  rw[hc,ak2 x2]
  have:=ὣ
  exact ą (by linarith) tp.le
 have at2:∀ τ:ℝ,|τ|=A → Bh*x^c/(|τ| *G) ≤ 960000*Q:=by
  intro τ u0
  rw[u0]
  have baz:0<G:=by linarith
  have xo:0<A*G:=by positivity
  have h1:Bh*x^c ≤ 960000*x*G^2:=by
   have:=Ď ayt hxc (by positivity) (by positivity)
   linarith
  have hxl:960000*x*G ≤ 960000*x*G^2:=by
   have:=î (show G ≤ G^2 by linarith) tp.le
   linarith
  calc Bh*x^c/(A*G) ≤ 960000*x*G^2/(A*G):=
        ř h1 xo.le
   _=960000*x*G/A:=by field_simp
   _ ≤ 960000*x*G/T:=Ş (by positivity) ua ar5
   _ ≤ 960000*x*G^2/T:=ř hxl ua.le
   _=960000*Q:=by rw[hQ]; ring
 have bc7:‖K‖ ≤ 960000*Q:=by
  have:=𝔢 x2 (τ:=-A) (a:=-1/2) (b:=c) (B:=Bh) (by linarith)
   (by linarith) ays (ayu (-A) (by rw[ſ,Ċ U]))
  exact this.trans (at2 (-A) (by rw[ſ,Ċ U]))
 have bc8:‖O‖ ≤ 960000*Q:=by
  have:=𝔢 x2 (τ:=A) (a:=-1/2) (b:=c) (B:=Bh) (by linarith)
   (by linarith) ays (ayu A (Ċ U))
  exact this.trans (at2 A (Ċ U))
 set Bl:ℝ:=uh+13124*Ñ (1800*A^2)+421 with hBl
 have a5k:0 ≤ Bl:=by positivity
 have a1e:∀ t∈Icc (-A) A,‖Ô Î (((-1/2:ℝ):ℂ)+t *I)‖ ≤ Bl:=by
  intro t ht
  by_cases h4:|t|<4
  ·have:=ak3 t ⟨by linarith[(abs_lt.mp h4).1],by linarith[(abs_lt.mp h4).2]⟩
   linarith
  ·push Not at h4
   have h1:=afp h4
   have h2:Ñ (1800*t^2) ≤ Ñ (1800*A^2):=by
    apply Real.log_le_log (by have:0< |t|:=by linarith
                              have:0<t^2:=by rw[ ←  é]; exact Ķ this 2
                              linarith)
    have:t^2 ≤ A^2:=by
     rw[ ←  é t]; exact Ĉ (Ŕ _) (abs_le.mpr ⟨ht.1,ht.2⟩) 2
    linarith
   linarith
 have bez:‖Lf‖ ≤ (4*uh+738312)*Q:=by
  have h:=ak0 x2 U.le a5k a1e
  have hxh:x^(-1/2:ℝ) ≤ 1:=Ῡ x2.le (by norm_num)
  have ur:Ñ (1/2+A)-Ñ (1/2) ≤ 2*G:=by
   rw[ ←  ἥ (by linarith) (by norm_num)]
   have h5:Ñ ((1/2+A)/(1/2)) ≤ Ñ (5*x):=
    ĥ (by positivity) (by rw[ĕ (by norm_num)]; linarith)
   rw[Ļ (by norm_num) tp.ne'] at h5
   linarith[ag2]
  have aax:0 ≤ Ñ (1/2+A)-Ñ (1/2):=by
   rw[ ←  ἥ (by linarith) (by norm_num)]
   exact ĵ (by rw[Ĥ (by norm_num)]; linarith)
  have ba1:Bl ≤ uh+92289*G:=by rw[hBl]; linarith
  calc ‖Lf‖ ≤ 4*Bl*x^(-1/2:ℝ)*(Ñ (1/2+A)-Ñ (1/2)):=h
   _ ≤ 4*Bl*1*(2*G):=by gcongr
   _ ≤ 4*(uh+92289*G)*1*(2*G):=by gcongr
   _ ≤ (4*uh+738312)*G^2:=by
       have:=î aqt aa9
       linarith
   _ ≤ (4*uh+738312)*Q:=î hQ1 (by positivity)
 have hRP:‖R-2*π*((Ö x:ℝ):ℂ)‖ ≤ 2500*Q:=by
  have h1:R=∫ t:ℝ in (-A)..A,ý (λ n ↦ (ph n:ℂ))
    ((c:ℂ)+t *I)*((x:ℂ)^((c:ℂ)+t *I)/((c:ℂ)+t *I)):=ar3 x2
  rw[h1]
  have h2:=Á.aoq hx (by linarith) (show A ≤ 2*x by linarith)
  refine h2.trans ?_
  calc 2500*x*Ñ x^2/A ≤ 2500*x*Ñ x^2/T:=
        Ş (by positivity) ua ar5
   _=2500*Q:=by rw[hQ,ayq]; ring
 have ba2:‖2*(π:ℂ)*J‖ ≤ 7*‖J‖*Q:=by
  rw[ĉ,ĉ,ţ,Ĺ,Ě,
   Ċ Ŗ]
  have:=ἔ
  have V:=ċ J
  have h1:2*π*‖J‖ ≤ 7*‖J‖:=ą (by linarith) V
  have h2:‖J‖*1 ≤ ‖J‖*Q:=î (by linarith) V
  linarith
 have uj:(Ÿ T).toFinset ⊆ Z':=by
  intro ρ s8
  rw[Ğ] at s8
  rw[Y,Ğ]
  exact ⟨s8.1,s8.2.1,ī s8.2.2 ar5⟩
 set D:=Z' \ (Ÿ T).toFinset with hD
 have ayv:∀ ρ∈D,Î ρ=0∧0<ρ.re∧T< |ρ.im|∧|ρ.im| ≤ T+1:=by
  intro ρ s8
  rw[hD,Ν,Y,Ğ,Ğ] at s8
  obtain ⟨⟨V,tu,um⟩,hnot⟩:=s8
  refine ⟨V,tu, ?_,by linarith⟩
  by_contra hle; push Not at hle
  exact hnot ⟨V,tu,hle⟩
 have hDb:=alv x2 hT D ayv
 have be0:24*Ñ (1800*(T+1/2)^2)*x/T ≤ 84*Q:=by
  have h1:Ñ (1800*(T+1/2)^2) ≤ 7*G:=ᾍ aov (by linarith) (by linarith)
  have h2:24*Ñ (1800*(T+1/2)^2)*x ≤ 84*(x*G^2):=by
   have:=ą h1 tp.le
   have h3:=î aqt tp.le
   linarith
  calc 24*Ñ (1800*(T+1/2)^2)*x/T ≤ 84*(x*G^2)/T:=
        ř h2 ua.le
   _=84*Q:=by rw[hQ]; ring
 have u8:∑ ρ∈(Ÿ T).toFinset,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ
   = Sz-∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ:=by
  rw[hSz,hD, ←  Finset.sum_sdiff uj]; ring
 have hE:‖((Ö x:ℝ):ℂ)-(x:ℂ)+Sz‖ ≤ 
   ‖R-2*π*((Ö x:ℝ):ℂ)‖+‖2*(π:ℂ)*J‖+‖K‖+‖O‖+‖Lf‖:=by
  have hpi:(1:ℝ) ≤ ‖2*(π:ℂ)‖:=by
   rw[ĉ,ţ,Ĺ,Ě,
    Ċ Ŗ]
   have:=ᾝ; linarith
  have hn:=ĸ norm abd
  rw[ĉ] at hn
  have hX:‖-(R-2*π*((Ö x:ℝ):ℂ))-2*π*J+I*K-I*O+Lf‖ ≤ 
    ‖R-2*π*((Ö x:ℝ):ℂ)‖+‖2*(π:ℂ)*J‖+‖K‖+‖O‖+‖Lf‖:=by
   have e1:=Ś (-(R-2*π*((Ö x:ℝ):ℂ))-2*π*J+I*K
    - I*O) Lf
   have e2:=Ũ (-(R-2*π*((Ö x:ℝ):ℂ))-2*π*J+I*K)
    (I*O)
   have e3:=Ś (-(R-2*π*((Ö x:ℝ):ℂ))-2*π*J) (I*K)
   have e4:=Ũ (-(R-2*π*((Ö x:ℝ):ℂ))) (2*π*J)
   rw[Τ] at e4
   rw[ĉ,ᾱ,Œ] at e2 e3
   linarith
  have V:‖((Ö x:ℝ):ℂ)-(x:ℂ)+Sz‖ ≤ 
    ‖2*(π:ℂ)‖*‖((Ö x:ℝ):ℂ)-(x:ℂ)+Sz‖:=
   le_mul_of_one_le_left (ċ _) hpi
  linarith
 calc ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ ρ∈(Ÿ T).toFinset,
       (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖
   = ‖(((Ö x:ℝ):ℂ)-(x:ℂ)+Sz)-
       ∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖:=by
       rw[u8]; ring_nf
  _ ≤ ‖((Ö x:ℝ):ℂ)-(x:ℂ)+Sz‖+
        ‖∑ ρ∈D,(Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖:=Ũ _ _
  _ ≤ (2500*Q+7*‖J‖*Q+960000*Q+960000*Q+(4*uh+738312)*Q)+84*Q:=by
      gcongr
      ·linarith
      ·linarith
  _ ≤ (2700000+8*uh+7*‖Ô Î 0‖)*x*Ñ x^2/T:=by
      have e:(2700000+8*uh+7*‖J‖)*x*G^2/T=
        (2700000+8*uh+7*‖J‖)*Q:=by rw[hQ]; ring
      rw[e]
      have:0 ≤ uh*Q:=Ģ aa9 (by linarith)
      linarith
end Â
namespace Â
open Complex Set Filter Topology Metric Ã
open scoped Real Interval
lemma a1f {x T:ℝ} (J:2 ≤ x) (E:2 ≤ T) (D:T<10):
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ ρ∈(Ÿ T).toFinset,
      (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ 
   30*(7+∑ ρ∈(Ÿ 10).toFinset,(Ï Î ρ:ℝ)/‖ρ‖)*
    x*Ñ x^2/T:=by
 classical
 have B:0<x:=by linarith
 have H:0<T:=by linarith
 set M:=∑ ρ∈(Ÿ 10).toFinset,(Ï Î ρ:ℝ)/‖ρ‖ with U
 have G:(Ÿ T).toFinset ⊆ (Ÿ 10).toFinset:=by
  intro ρ d
  rw[Ğ] at d ⊢
  exact ⟨d.1,d.2.1,ī d.2.2 D.le⟩
 have q:∀ ρ∈(Ÿ 10).toFinset,ρ∉(Ÿ T).toFinset → 
   0 ≤ (Ï Î ρ:ℝ)/‖ρ‖:=λ _ _ _ ↦ by positivity
 have N:0 ≤ M:=ŧ (λ _ _ ↦ by positivity)
 have O:‖∑ ρ∈(Ÿ T).toFinset,
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ x*M:=by
  refine (afs (by linarith) _ (λ ρ d ↦ by
   rw[Ğ] at d; exact ⟨d.1,d.2.1⟩)).trans ?_
  exact î (Ŷ G q) B.le
 have hψ:Ö x ≤ 6*x:=by
  have Q:=Chebyshev.psi_le_const_mul_self B.le
  have X:Ñ 4<2:=by
   rw[show (4:ℝ)=2^2 by norm_num,ń]
   have:=Μ; push_cast; linarith
  nlinarith
 have k:=Chebyshev.psi_nonneg x
 have A:‖((Ö x:ℝ):ℂ)-(x:ℂ)+∑ ρ∈(Ÿ T).toFinset,
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ x*(7+M):=by
  have P:=Ś (((Ö x:ℝ):ℂ)-(x:ℂ)) (∑ ρ∈(Ÿ T).toFinset,
   (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ)
  have K:=Ũ ((Ö x:ℝ):ℂ) (x:ℂ)
  rw[Ĺ,Ě,ġ k,Ĺ,
   Ě,Ċ B] at K
  linarith
 have W:0.69<Ñ x:=by
  have:=ĥ (by norm_num) J
  have:=ὠ; linarith
 have L:(1:ℝ) ≤ 3*Ñ x^2:=by nlinarith
 refine A.trans ?_
 have V:x*(7+M) ≤ x*(7+M)*(3*Ñ x^2):=by
  have:0 ≤ x*(7+M):=by positivity
  nlinarith
 have R:x*(7+M)*(3*Ñ x^2)*1 ≤ x*(7+M)*(3*Ñ x^2)*(10/T):=
  î (by rw[Ĥ H]; linarith) (by positivity)
 calc x*(7+M) ≤ x*(7+M)*(3*Ñ x^2)*(10/T):=by linarith
  _=30*(7+M)*x*Ñ x^2/T:=by ring
lemma ar6:∃ C:ℝ,∀ x T:ℝ,2 ≤ x → 2 ≤ T → T ≤ x → 
  ‖((Ö x:ℝ):ℂ)-(x:ℂ)+
   ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T},
    (Ï Î ρ:ℂ)*(x:ℂ)^ρ/ρ‖ ≤ C*x*Ñ x^2/T:=by
 obtain ⟨uh,H,G⟩:=afq
 set M:=∑ ρ∈(Ÿ 10).toFinset,(Ï Î ρ:ℝ)/‖ρ‖
 set D:ℝ:=30*(7+M)
 set E:ℝ:=2700000+8*uh+7*‖Ô Î 0‖
 refine ⟨max D E,λ x T L P J ↦ ?_⟩
 have Q:({ρ:ℂ | Î ρ=0∧0<ρ.re∧|ρ.im| ≤ T}:Set ℂ).Finite:=Ÿ T
 rw[Ϛ _ Q]
 have V:0<x:=by linarith
 have W:0<T:=by linarith
 have U:0 ≤ x*Ñ x^2/T:=by positivity
 have K:∀ C:ℝ,C ≤ max D E → C*x*Ñ x^2/T ≤ max D E*x*Ñ x^2/T:=by
  intro C O
  have:=ą O U
  calc C*x*Ñ x^2/T=C*(x*Ñ x^2/T):=by ring
   _ ≤ max D E*(x*Ñ x^2/T):=this
   _=max D E*x*Ñ x^2/T:=by ring
 by_cases z:T<10
 ·exact (a1f L P z).trans (K D (ğ _ _))
 ·push Not at z
  exact (a1c H G L z J).trans (K E (ļ _ _))
end Â
end

namespace Fleet687.ExplicitSplit

open Filter Chebyshev

/-- The truncated explicit formula bounds the endpoint errors at the chosen height.
The elementary prime-power estimate transfers the same conclusion from psi to theta. -/
theorem remainder : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H1 := by
  obtain ⟨c, explicit⟩ := (Â.ar6 : È.EF)
  let C := max c 0
  have C₀ : 0 ≤ C := le_max_right _ _
  have controlE := È.𝔞 (by norm_num : (1329:ℝ)/2128 < 5/8) (128*C)
  have controlP := È.𝔞 (by norm_num : (1:ℝ)/2 < 5/8) 128
  have castTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have heightTop : Tendsto (fun n : ℕ => (n:ℝ)^((799:ℝ)/2128)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 799/2128)).comp castTop
  filter_upwards [castTop.eventually controlE, castTop.eventually controlP,
    castTop.eventually_ge_atTop (Real.exp 1), heightTop.eventually_ge_atTop 2] with n e p large high
  let x : ℝ := n
  let h := x^((5:ℝ)/8)
  let T := x^((799:ℝ)/2128)
  let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (y:ℂ)^ρ / ρ
  change 128*C*(x^((1329:ℝ)/2128)*Real.log x^2) ≤ h at e
  change 128*(x^((1:ℝ)/2)*Real.log x^2) ≤ h at p
  change Real.exp 1 ≤ x at large
  change 2 ≤ T at high
  have x₂ : 2 ≤ x := (by linarith [Real.add_one_le_exp (1:ℝ)] : 2 ≤ Real.exp 1).trans large
  have x₀ : 0 < x := by linarith
  have x₁ : 1 ≤ x := by linarith
  have h₀ : 0 ≤ h := Real.rpow_nonneg x₀.le _
  have hle : h ≤ x := (Real.rpow_le_rpow_of_exponent_le x₁ (by norm_num : (5:ℝ)/8 ≤ 1)).trans_eq
    (Real.rpow_one _)
  have tx : T ≤ x := (Real.rpow_le_rpow_of_exponent_le x₁ (by norm_num : (799:ℝ)/2128 ≤ 1)).trans_eq
    (Real.rpow_one _)
  have t₀ : 0 < T := by linarith
  have l₁ : 1 ≤ Real.log x := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) large
  have split : x/T = x^((1329:ℝ)/2128) := by
    calc
      _ = x^(1:ℝ)/x^((799:ℝ)/2128) := by rw [Real.rpow_one]
      _ = x^((1:ℝ)-799/2128) := (Real.rpow_sub x₀ _ _).symm
      _ = _ := by norm_num
  let E : ℝ → ℂ := fun y => ((theta y:ℝ):ℂ)-(y:ℂ)+Z y
  have endpoint (y : ℝ) (lo : x ≤ y) (hi : y ≤ 2*x) : ‖E y‖ ≤ h/8 := by
    have y₁ : 1 ≤ y := x₁.trans lo
    have y₀ : 0 < y := x₀.trans_le lo
    have ly : 0 ≤ Real.log y := Real.log_nonneg y₁
    have logBound : Real.log y ≤ 2*Real.log x := by
      have up : y ≤ x*x := hi.trans (mul_le_mul_of_nonneg_right x₂ x₀.le)
      calc
        _ ≤ Real.log (x*x) := Real.log_le_log y₀ up
        _ = _ := by rw [Real.log_mul x₀.ne' x₀.ne']; ring
    have sqrtBound : Real.sqrt y ≤ 2*x^((1:ℝ)/2) := by
      calc
        _ ≤ Real.sqrt (4*x) := Real.sqrt_le_sqrt (by linarith)
        _ = _ := by
          rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num,
            Real.sqrt_eq_rpow]
    have psiError := explicit y T (x₂.trans lo) high (tx.trans lo)
    change ‖((psi y:ℝ):ℂ) - (y:ℂ) + Z y‖ ≤ c*y*Real.log y^2/T at psiError
    have major : c*y*Real.log y^2/T ≤ C*(2*x)*(2*Real.log x)^2/T := by
      calc
        _ ≤ C*y*Real.log y^2/T :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c 0) y₀.le)
              (sq_nonneg _)) t₀.le
        _ ≤ _ := by gcongr
    have emain : C*(2*x)*(2*Real.log x)^2/T =
        8*C*(x^((1329:ℝ)/2128)*Real.log x^2) := by rw [← split]; ring
    have primePowers : psi y - theta y ≤ 8*(x^((1:ℝ)/2)*Real.log x^2) := by
      calc
        _ ≤ 2*Real.sqrt y*Real.log y := psi_sub_theta_le y₁
        _ ≤ 2*(2*x^((1:ℝ)/2))*(2*Real.log x) := by gcongr
        _ = 8*x^((1:ℝ)/2)*Real.log x := by ring
        _ ≤ 8*x^((1:ℝ)/2)*Real.log x^2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.log x-1)]) (by positivity)
        _ = _ := by ring
    have expanded : E y =
        (((psi y:ℝ):ℂ)-(y:ℂ)+Z y) - ((psi y-theta y:ℝ):ℂ) := by
      dsimp only [E]
      push_cast
      ring
    calc
      _ ≤ ‖((psi y:ℝ):ℂ)-(y:ℂ)+Z y‖ + ‖((psi y-theta y:ℝ):ℂ)‖ := by
        rw [expanded]
        exact norm_sub_le _ _
      _ ≤ h/8 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (theta_le_psi y))]
        nlinarith [psiError.trans (major.trans_eq emain)]
  change ‖((theta (x+h) - theta x - h : ℝ):ℂ) + (Z (x+h)-Z x)‖ ≤ h/4
  have regroup : ((theta (x+h) - theta x - h : ℝ):ℂ) + (Z (x+h)-Z x) = E (x+h)-E x := by
    dsimp only [E]
    push_cast
    ring
  rw [regroup]
  have upper : ‖E (x+h)‖ ≤ h/8 := endpoint (x+h) (by linarith) (by linarith)
  have lower : ‖E x‖ ≤ h/8 := endpoint x le_rfl (by linarith)
  exact (norm_sub_le _ _).trans (by linarith only [upper, lower])

end Fleet687.ExplicitSplit

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2.H1 := Fleet687.ExplicitSplit.remainder
