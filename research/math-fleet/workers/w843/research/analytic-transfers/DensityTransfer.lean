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
namespace Å
open Complex Set Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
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
end Å
end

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
lemma ᾙ {τ:ℝ} (p:4 ≤ τ) {P m:ℕ} (q:1 ≤ P) (j:P ≤ m) (z:m<2*P)
  (A:(P:ℝ) ≤ 2*τ^10):
  ‖∑ n∈Icc P m,æ (Ý (τ^5/(2*π)) n)‖^2 ≤ 2000*P*τ^2:=by
 have G:0<τ:=by linarith
 by_cases B:m=P
 ·have k:‖∑ n∈Icc P m,æ (Ý (τ^5/(2*π)) n)‖=1:=by
   rw[B,Finset.Icc_self,nw,Η]
  rw[k]
  have E:(1:ℝ) ≤ P:=by exact_mod_cast q
  have:(16:ℝ) ≤ τ^2:=(ἢ p).2.2.2.1
  nlinarith
 rcases ų (P:ℝ) (τ^2) with k | k
 ·exact a34 z G k
 rcases ų (P:ℝ) (τ^3) with C | C
 ·exact a0c p rfl q j z k C
 rcases ų (P:ℝ) (τ^5) with D | D
 ·exact axa p rfl q (by omega) z C D
 ·exact a0e p rfl q j z D A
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

namespace Fleet687.Analysis

def CriticalGrowth : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ,
    ‖riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)‖ ≤ K*(|t|+3)^((33:ℝ)/200)

end Fleet687.Analysis

section
namespace É
open Complex MeasureTheory Set Metric
open scoped Real
lemma aci {α:Type*} [MeasurableSpace α] {μ:Measure α} {f g:α → ℝ}
  (_:∀ x,0 ≤ f x) (_:∀ x,0 ≤ g x) (V:Þ (λ x ↦ f x^2) μ)
  (hg:Þ (λ x ↦ g x^2) μ) (N:Þ (λ x ↦ f x*g x) μ):
  ∫ x,f x*g x ∂μ ≤ å (∫ x,f x^2 ∂μ)*å (∫ x,g x^2 ∂μ):=by
 set A:=∫ x,f x^2 ∂μ
 set B:=∫ x,g x^2 ∂μ
 have X:0 ≤ A:=ă (λ x ↦ ĩ _)
 have W:0 ≤ B:=ă (λ x ↦ ĩ _)
 have j:∀ l:ℝ,0<l → ∫ x,f x*g x ∂μ ≤ (l*A+B/l)/2:=by
  intro l hl
  have U:∫ x,f x*g x ∂μ ≤ ∫ x,(l*f x^2+g x^2/l)/2 ∂μ:=by
   apply integral_mono N
   ·exact ((V.const_mul l).add (hg.div_const l)).div_const 2
   ·intro x
    have:0 ≤ (l*f x-g x)^2/l:=by positivity
    have e:(l*f x^2+g x^2/l)/2-f x*g x=(l*f x-g x)^2/l/2:=by
     field_simp; ring
    simp only
    linarith
  have Y:∫ x,(l*f x^2+g x^2/l)/2 ∂μ=(l*A+B/l)/2:=by
   rw[integral_div,integral_add (V.const_mul l) (hg.div_const l),ù,
    integral_div]
  linarith
 rcases ῧ X with G | L
 ·
  rw[ ←  G,Real.sqrt_zero,þ]
  refine sm (λ ε hε ↦ ?_)
  have:=j (B/ε+1) (by positivity)
  rw[ ←  G,ê,ϟ] at this
  have Z:B/(B/ε+1)/2 ≤ ε:=by
   rw[div_div,ĕ (by positivity)]
   have:B ≤ ε*((B/ε+1)*2):=by
    have:ε*((B/ε+1)*2)=2*B+2*ε:=by field_simp
    rw[this]; linarith
   exact this
  linarith
 rcases ῧ W with H | Q
 ·rw[ ←  H,Real.sqrt_zero,ê]
  refine sm (λ ε hε ↦ ?_)
  have:=j (ε/(A+1)) (by positivity)
  rw[ ←  H,zero_div,ŵ] at this
  have Z:ε/(A+1)*A/2 ≤ ε:=by
   have:ε/(A+1)*A ≤ ε:=by
    rw[ῇ,ĕ (by positivity)]; nlinarith
   linarith
  linarith
 ·have K:A=å A*å A:=(ὧ X).symm
  have J:B=å B*å B:=(ὧ W).symm
  obtain ⟨C,E⟩:∃ x,x=å A:=⟨_,rfl⟩
  obtain ⟨D,F⟩:∃ x,x=å B:=⟨_,rfl⟩
  rw[ ←  E] at K ⊢
  rw[ ←  F] at J ⊢
  have P:0<C:=by rw[E]; exact ὀ.mpr L
  have O:0<D:=by rw[F]; exact ὀ.mpr Q
  have:=j (D/C) (by positivity)
  have U:D/C*A=D*C:=by
   rw[ῇ,𝔣 P.ne',K]; ring
  have Y:B/(D/C)=D*C:=by
   rw[𝔱,𝔣 O.ne',J]; ring
  rw[U,Y] at this
  linarith
lemma ᾈ {x w:ℂ} {r:ℝ} (h:‖x-w‖ ≤ r):w.re-r ≤ x.re∧x.re ≤ w.re+r:=by
 have:=ϡ (x-w)
 rw[Complex.sub_re] at this
 have:=abs_le.mp (this.trans h)
 constructor <;> linarith[this.1,this.2]
noncomputable def ģ (F:ℂ → ℂ) (σ:ℝ):ℝ:=∫ t:ℝ,‖F (σ+t *I)‖^2
lemma ahw (F:ℂ → ℂ) {a b δ M:ℝ} (hab:a<b) (uf:0<δ)
  (hF:à ℂ F {s | a-δ<s.re∧s.re<b+δ})
  (hM:∀ s:ℂ,a-δ<s.re → s.re<b+δ → ‖F s‖ ≤ M)
  (hJa:Þ (λ t:ℝ ↦ ‖F (a+t *I)‖^2))
  (hJb:Þ (λ t:ℝ ↦ ‖F (b+t *I)‖^2))
  {u:ℝ} (x8:a ≤ u) (hu2:u ≤ b) (R:ℝ):
  ∫ t in Icc (-R) R,‖F (u+t *I)‖^2 ≤ 
   ģ F a^((b-u)/(b-a))*ģ F b^((u-a)/(b-a)):=by
 set D:Set ℂ:={s | a-δ<s.re∧s.re<b+δ} with hD
 have axi:IsOpen D:=
  (ᾂ Χ ό).inter
   (ᾂ ό Χ)
 have hM0:0 ≤ M:=(ċ _).trans (hM a (by simp; linarith) (by simp; linarith))
 set μ:Measure ℝ:=volume.restrict (Icc (-R) R) with hμ
 have:IsFiniteMeasure μ:=by rw[hμ]; exact isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
 have axj:è F D:=hF.continuousOn
 have U:∀ z:ℂ,a-δ<z.re → z.re<b+δ → â (λ t:ℝ ↦ F (z+t *I)):=by
  intro z X h2
  have hc:â (λ t:ℝ ↦ z+(t:ℂ)*I):=by fun_prop
  refine axj.comp_continuous hc (λ t ↦ ?_)
  show z+(t:ℂ)*I∈D
  simp only[hD,Ἄ,add_re,mul_re,ð,I_re,ê,ā,I_im,
   ĝ,Α,ŵ]
  exact ⟨X,h2⟩
 set g:ℝ → ℂ:=λ t ↦ (Ø ℂ) (F (u+t *I)) with hg
 have hgc:â g:=by
  have:=U u (by simp; linarith) (by simp; linarith)
  exact continuous_conj.comp this
 have G:∀ t,‖g t‖ ≤ M:=by
  intro t; simp only[hg,Ἂ]
  exact hM _ (by simp; linarith) (by simp; linarith)
 set K:ℝ:=∫ t,‖F (u+t *I)‖^2 ∂μ with hK
 have ya:0 ≤ K:=ă (λ _ ↦ ĩ _)
 set Φ:ℂ → ℂ:=λ z ↦ ∫ t,F (z+t *I)*g t ∂μ with hΦ
 have a38:Φ u=(K:ℂ):=by
  simp only[hΦ,hK,hg]
  rw[ ←  sn]
  refine integral_congr_ae (Ż (λ t ↦ ?_))
  simp only
  rw[ῦ]; push_cast; ring
 have auq:∀ w:ℂ,a-δ/2<w.re → w.re<b+δ/2 → ‖deriv F w‖ ≤ M/(δ/4):=by
  intro w X h2
  apply gu (by positivity)
  ·apply i2
   apply hF.mono
   intro x E
   rw[n3 w (show δ/4≠0 by positivity)] at E
   rw[á,Ņ] at E
   have:=ᾈ E
   show a-δ<x.re∧x.re<b+δ
   constructor <;> linarith[this.1,this.2]
  ·intro x E
   rw[mem_sphere,Ņ] at E
   have:=ᾈ E.le
   exact hM x (by linarith[this.1]) (by linarith[this.2])
 have aur:∀ z:ℂ,a-δ/4 ≤ z.re → z.re ≤ b+δ/4 → ë ℂ Φ z:=by
  intro z X h2
  have Z:∀ x∈ball z (δ/8),a-δ/2<x.re∧x.re<b+δ/2:=by
   intro x E
   rw[mem_ball,Ņ] at E
   have:=ᾈ E.le
   constructor <;> linarith[this.1,this.2]
  have Y:∀ (x:ℂ) (t:ℝ),(x+t *I).re=x.re:=by intro x t; simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
   (F:=λ x t ↦ F (x+t *I)*g t) (F':=λ x t ↦ deriv F (x+t *I)*g t)
   (x₀:=z) (bound:=λ _ ↦ M/(δ/4)*M) (ball_mem_nhds z (by positivity:(0:ℝ)<δ/8))
   ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  ·filter_upwards[ball_mem_nhds z (by positivity:(0:ℝ)<δ/8)] with x E
   have:=Z x E
   exact ((U x (by linarith[this.1]) (by linarith[this.2])).mul hgc).aestronglyMeasurable
  ·refine Integrable.of_bound (C:=M*M) ?_ ?_
   ·exact ((U z (by linarith) (by linarith)).mul hgc).aestronglyMeasurable
   ·refine Ż (λ t ↦ ?_)
    rw[ĉ]
    exact Ď (hM _ (by rw[Y]; linarith) (by rw[Y]; linarith)) (G t)
     (ċ _) hM0
  ·exact (((measurable_deriv F).comp (by fun_prop:Measurable λ t:ℝ ↦ z+t *I)).mul
    hgc.measurable).aestronglyMeasurable
  ·refine Ż (λ t x E ↦ ?_)
   rw[ĉ]
   have:=Z x E
   exact Ď (auq _ (by rw[Y]; linarith[this.1]) (by rw[Y]; linarith[this.2]))
    (G t) (ċ _) (by positivity)
  ·exact integrable_const _
  ·refine Ż (λ t x E ↦ ?_)
   have:=Z x E
   have hd:ë ℂ F (x+t *I):=
    hF.differentiableAt (axi.mem_nhds (by
     simp only[hD,mem_ofPred_eq,Y]; constructor <;> linarith[this.1,this.2]))
   have X:ÿ (λ x ↦ x+(t:ℂ)*I) 1 x:=(𝔮 x).add_const _
   have h2:=hd.hasDerivAt.comp x X
   simp only[ĝ] at h2
   exact h2.mul_const (g t)
 have a39:∀ z:ℂ,a-δ/4 ≤ z.re → z.re ≤ b+δ/4 → ‖Φ z‖ ≤ M*M*μ.real univ:=by
  intro z X h2
  refine norm_integral_le_of_norm_le_const (Ż (λ t ↦ ?_))
  rw[ĉ]
  have Y:(z+t *I).re=z.re:=by simp
  exact Ď (hM _ (by rw[Y]; linarith) (by rw[Y]; linarith)) (G t)
   (ċ _) hM0
 have hgK:∫ t,‖g t‖^2 ∂μ=K:=by
  simp only[hg,Ἂ,hK]
 have atl:∀ (σ:ℝ),(σ=a∨σ=b) → 
   Þ (λ t:ℝ ↦ ‖F (σ+t *I)‖^2) → ∀ z:ℂ,z.re=σ → 
   ‖Φ z‖ ≤ å (ģ F σ)*å K:=by
  intro σ hσ hint z ñ
  have abi:a-δ<σ:=by rcases hσ with h | h <;> rw[h] <;> linarith
  have an7:σ<b+δ:=by rcases hσ with h | h <;> rw[h] <;> linarith
  have hzc:â (λ t:ℝ ↦ F (z+t *I)):=U z (by rw[ñ]; exact abi)
   (by rw[ñ]; exact an7)
  have hbF:∀ t:ℝ,‖F (z+t *I)‖ ≤ M:=λ t ↦ hM _ (by simp[ñ]; exact abi)
   (by simp[ñ]; exact an7)
  have a0j:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖^2) μ:=
   Integrable.of_bound (C:=M^2) (hzc.norm.pow 2).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (ĩ _)]
     exact Ĉ (ċ _) (hbF t) 2))
  have aje:Þ (λ t:ℝ ↦ ‖g t‖^2) μ:=
   Integrable.of_bound (C:=M^2) (hgc.norm.pow 2).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (ĩ _)]
     exact Ĉ (ċ _) (G t) 2))
  have a0k:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖*‖g t‖) μ:=
   Integrable.of_bound (C:=M*M) (hzc.norm.mul hgc.norm).aestronglyMeasurable
    (Ż (λ t ↦ by
     rw[Ě,ġ (by positivity)]
     exact Ď (hbF t) (G t) (ċ _) hM0))
  have X:‖Φ z‖ ≤ ∫ t:ℝ,‖F (z+t *I)‖*‖g t‖ ∂μ:=by
   refine (norm_integral_le_integral_norm _).trans (ϐ ?_)
   exact integral_congr_ae (Ż (λ t ↦ ĉ _ _))
  have h2:=aci (μ:=μ) (λ t:ℝ ↦ ċ (F (z+t *I)))
   (λ t:ℝ ↦ ċ (g t)) a0j aje a0k
  have h3:∫ t:ℝ,‖F (z+t *I)‖^2 ∂μ ≤ ģ F σ:=by
   have wu:∀ t:ℝ,z+(t:ℂ)*I=σ+((t+z.im:ℝ):ℂ)*I:=by
    intro t; apply Ὥ <;> (simp[ñ]; try ring)
   have adh:(λ t:ℝ ↦ ‖F (z+t *I)‖^2)=
     (λ t:ℝ ↦ ‖F (σ+((t+z.im:ℝ):ℂ)*I)‖^2):=by
    funext t; rw[wu t]
   have a0l:Þ (λ t:ℝ ↦ ‖F (z+t *I)‖^2):=by
    rw[adh]; exact hint.comp_add_right z.im
   calc ∫ t:ℝ,‖F (z+t *I)‖^2 ∂μ ≤ ∫ t:ℝ,‖F (z+t *I)‖^2:=
         setIntegral_le_integral a0l (Ż (λ _ ↦ ĩ _))
    _ = ģ F σ:=by
        rw[adh,ģ]
        exact integral_add_right_eq_self (λ t:ℝ ↦ ‖F (σ+t *I)‖^2) z.im
  rw[hgK] at h2
  refine X.trans (h2.trans ?_)
  gcongr
 have ñ:(u:ℂ)∈ß a b:=by
  simp[ß]; exact ⟨x8,hu2⟩
 have hdc:DiffContOnCl ℂ Φ (HadamardThreeLines.verticalStrip a b):=by
  apply i2
  intro z N
  have hcl:closure (HadamardThreeLines.verticalStrip a b) ⊆
    ß a b:=
   closure_minimal (λ x E ↦ Ioo_subset_Icc_self E)
    (isClosed_Icc.preimage ό)
  have:=hcl N
  simp only[ß,mem_preimage,mem_Icc] at this
  exact (aur z (by linarith[this.1]) (by linarith[this.2])).differentiableWithinAt
 have hB:BddAbove ((norm∘Φ) '' ß a b):=by
  refine ⟨M*M*μ.real univ, ?_⟩
  rintro _ ⟨z,N,rfl⟩
  simp only[ß,mem_preimage,mem_Icc] at N
  exact a39 z (by linarith[N.1]) (by linarith[N.2])
 have V:=HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hab ñ hdc hB
  (λ z N ↦ atl a (Or.inl rfl) hJa z N) (λ z N ↦ atl b (Or.inr rfl) hJb z N)
 rw[a38,Ĺ,Ě,ġ ya] at V
 simp only[ð] at V
 set θ:=(u-a)/(b-a) with hθ
 have hba:b-a≠0:=Υ (sub_pos.mpr hab)
 have zj:1-θ=(b-u)/(b-a):=by
  rw[hθ,eq_div_iff hba,sub_mul,qc _ hba]; ring
 rw[ ←  zj]
 have a4a:0 ≤ ģ F a:=ă (λ _ ↦ ĩ _)
 have a4b:0 ≤ ģ F b:=ă (λ _ ↦ ĩ _)
 have am9:0 ≤ θ:=Ū (by linarith) (by linarith)
 have bcp:0 ≤ 1-θ:=by rw[zj]; exact Ū (by linarith) (by linarith)
 change K ≤ _
 rcases ῧ ya with a4c | atm
 ·rw[ ←  a4c]; positivity
 have e1:(å (ģ F a)*å K)^(1-θ)*
   (å (ģ F b)*å K)^θ=
   å K*(å (ģ F a)^(1-θ)*å (ģ F b)^θ):=by
  rw[Ϝ (ϒ _) (ϒ _),
   Ϝ (ϒ _) (ϒ _)]
  have:å K^(1-θ)*å K^θ=å K:=by
   rw[ ←  œ (ὀ.mpr atm)]; simp
  calc _=(å K^(1-θ)*å K^θ)*
        (å (ģ F a)^(1-θ)*å (ģ F b)^θ):=by ring
   _=_:=by rw[this]
 rw[e1] at V
 set Q:=å (ģ F a)^(1-θ)*å (ģ F b)^θ with hQ
 have hsK:=ὀ.mpr atm
 have a4d:K=å K*å K:=(ὧ ya).symm
 have h4:å K ≤ Q:=by
  have a4e:å K*å K ≤ å K*Q:=by
   rw[ὧ ya]; exact V
  exact lg a4e hsK
 have hQ0:0 ≤ Q:=by positivity
 have h5:K ≤ Q*Q:=by
  calc K=å K*å K:=a4d
   _ ≤ Q*Q:=Ď h4 h4 hsK.le hQ0
 have e2:Q*Q=ģ F a^(1-θ)*ģ F b^θ:=by
  rw[hQ]
  have ea:å (ģ F a)^(1-θ)*å (ģ F a)^(1-θ)=
    ģ F a^(1-θ):=by
   rw[ ←  Ϝ (ϒ _) (ϒ _),ὧ a4a]
  have eb:å (ģ F b)^θ*å (ģ F b)^θ=ģ F b^θ:=by
   rw[ ←  Ϝ (ϒ _) (ϒ _),ὧ a4b]
  calc _=(å (ģ F a)^(1-θ)*å (ģ F a)^(1-θ))*
        (å (ģ F b)^θ*å (ģ F b)^θ):=by ring
   _=_:=by rw[ea,eb]
 rw[ ←  e2]; exact h5
end É
namespace É
open Complex Finset MeasureTheory
open scoped Real
lemma 𝓾 (p:ℕ) (f:1 ≤ p):
  ∀ j,∑ i∈Ó j,1/((p+1+i:ℕ):ℝ)^2 ≤ 1/(p:ℝ)-1/((p+j:ℕ):ℝ):=by
 have C:(0:ℝ)<p:=by exact_mod_cast f
 intro j
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[ἱ]
  have B:(0:ℝ)<((p+j:ℕ):ℝ):=by exact_mod_cast (show 0<p+j by omega)
  have D:1/((p+1+j:ℕ):ℝ)^2 ≤ 1/((p+j:ℕ):ℝ)-1/((p+(j+1):ℕ):ℝ):=by
   have k:((p+1+j:ℕ):ℝ)=((p+j:ℕ):ℝ)+1:=by push_cast; ring
   have A:((p+(j+1):ℕ):ℝ)=((p+j:ℕ):ℝ)+1:=by push_cast; ring
   rw[k,A]
   set q:=((p+j:ℕ):ℝ)
   rw[div_sub_div _ _ B.ne' (by positivity),ħ (by positivity) (by positivity)]
   nlinarith
  linarith
lemma 𝖕 (T:Finset ℕ) (p:ℕ) (A:1 ≤ p) (z:∀ k∈T,p<k):
  ∑ k∈T,1/(k:ℝ)^2 ≤ 1/(p:ℝ):=by
 rcases T.eq_empty_or_nonempty with C | f
 ·simp[C]
 set M:=T.max' f
 have B:T ⊆ Icc (p+1) M:=λ k d ↦ 
  ē.mpr ⟨z k d,T.le_max' k d⟩
 have D:p<M:=z M (T.max'_mem f)
 calc ∑ k∈T,1/(k:ℝ)^2 ≤ ∑ k∈Icc (p+1) M,1/(k:ℝ)^2:=
       Ŷ B (λ _ _ _ ↦ by positivity)
  _ = ∑ i∈Ó (M-p),1/((p+1+i:ℕ):ℝ)^2:=by
      rw[ ←  Ὡ,ᾅ,
       show M+1-(p+1)=M-p by omega]
  _ ≤ 1/(p:ℝ)-1/((p+(M-p):ℕ):ℝ):=𝓾 p A _
  _ ≤ 1/(p:ℝ):=by
      have:(0:ℝ) ≤ 1/((p+(M-p):ℕ):ℝ):=by positivity
      linarith
lemma 𝓛 {x:ℝ} (c:0<x):Ù (-x) ≤ 1/x:=by
 rw[ὸ, ←  ώ]
 apply Ἴ c
 linarith[ϓ x]
noncomputable def ϖ (Y:ℝ) (m n:ℕ):ℝ:=
 Ù (-(Y^2*(Ñ m-Ñ n)^2/4))
lemma 𝓑 (Y:ℝ) (m n:ℕ):ϖ Y m n=ϖ Y n m:=by
 unfold ϖ; congr 2; ring
lemma ap7 (Y:ℝ) (m n:ℕ):ϖ Y m n ≤ 1:=by
 unfold ϖ; rw[ῤ]
 have:0 ≤ Y^2*(Ñ m-Ñ n)^2/4:=by positivity
 linarith
lemma axm {Y:ℝ} (M:6 ≤ Y) {m n:ℕ} (C:1 ≤ n) (J:2*n< m):
  ϖ Y m n ≤ 3/Y*((n:ℝ)^2*(1/(m:ℝ)^2)):=by
 have A:(0:ℝ)<n:=by exact_mod_cast C
 have z:(0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
 have E:(2:ℝ)*n ≤ m:=by exact_mod_cast J.le
 set u:=Ñ m-Ñ n with L
 have j:u=Ñ ((m:ℝ)/n):=by rw[ἥ z.ne' A.ne']
 have D:Ñ 2 ≤ u:=by
  rw[j]; apply ĥ (by norm_num)
  rw[Ĥ A]; linarith
 have F:=ὠ
 have G:0<u:=by linarith
 have B:4 ≤ Y*u:=by nlinarith
 have N:Y^2*u^2/4>=Y*u:=by nlinarith
 have k:Ù u=(m:ℝ)/n:=by rw[j,ϛ (by positivity)]
 have H:Ù (-(2*u))=(n:ℝ)^2*(1/(m:ℝ)^2):=by
  rw[ὸ,show 2*u=u+u by ring,Į,k]
  field_simp
 have K:Ù (-((Y-2)*u)) ≤ 3/Y:=by
  refine (𝓛 (by nlinarith)).trans ?_
  rw[ħ (by nlinarith) (by linarith)]
  nlinarith
 unfold ϖ
 calc Ù (-(Y^2*u^2/4)) ≤ Ù (-(Y*u)):=Ŏ.mpr (by linarith)
  _ = Ù (-(2*u))*Ù (-((Y-2)*u)):=by
      rw[ ←  Į]; congr 1; ring
  _ ≤ (n:ℝ)^2*(1/(m:ℝ)^2)*(3/Y):=by
      rw[H]; exact î K (by positivity)
  _=_:=by ring
lemma an8 {m n:ℕ} (B:1 ≤ n) (k:n< m) (A:m ≤ 2*n):
  (((m-n:ℕ):ℝ)/(2*n)) ≤ Ñ m-Ñ n:=by
 have z:(0:ℝ)<n:=by exact_mod_cast B
 have j:(0:ℝ)< m:=by exact_mod_cast (show 0< m by omega)
 rw[ ←  ἥ j.ne' z.ne']
 have:=ἠ (show (0:ℝ)< m/n by positivity)
 have q:(m:ℝ) ≤ 2*n:=by exact_mod_cast A
 have e:1-((m:ℝ)/n)⁻¹=((m:ℝ)-n)/m:=by field_simp
 rw[e] at this
 have u:((m-n:ℕ):ℝ)=(m:ℝ)-n:=by rw[ὁ k.le]
 rw[u]
 refine ī ?_ this
 apply Ş (by linarith[show (n:ℝ)< m by exact_mod_cast k]) j q
lemma akf {m n:ℕ} (q:1 ≤ m) (j:m<n):
  (((n-m:ℕ):ℝ)/(2*n)) ≤ Ñ n-Ñ m:=by
 have u:(0:ℝ)< m:=by exact_mod_cast q
 have z:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
 rw[ ←  ἥ z.ne' u.ne']
 have:=ἠ (show (0:ℝ)<n/m by positivity)
 have e:1-((n:ℝ)/m)⁻¹=((n:ℝ)-m)/n:=by field_simp
 rw[e] at this
 have A:((n-m:ℕ):ℝ)=(n:ℝ)-m:=by rw[ὁ j.le]
 rw[A]
 refine ī ?_ this
 have:0 ≤ (n:ℝ)-m:=by linarith[show (m:ℝ)<n by exact_mod_cast j]
 rw[ħ (by positivity) z]
 nlinarith
lemma 𝓳 {Y:ℝ} (G:0<Y) {n k:ℕ} (E:1 ≤ n) (q:1 ≤ k) {u:ℝ}
  (B:(k:ℝ)/(2*n) ≤ |u|):
  Ù (-(Y^2*u^2/4)) ≤ 16*(n:ℝ)^2/Y^2*(1/(k:ℝ)^2):=by
 have F:(0:ℝ)<n:=by exact_mod_cast E
 have D:(0:ℝ)<k:=by exact_mod_cast q
 have C:((k:ℝ)/(2*n))^2 ≤ u^2:=by
  rw[ ←  é u]; exact Ĉ (by positivity) B 2
 set x:=Y^2*(k:ℝ)^2/(16*(n:ℝ)^2) with j
 have A:0<x:=by positivity
 have z:x ≤ Y^2*u^2/4:=by
  have e:x=Y^2*((k:ℝ)/(2*n))^2/4:=by rw[j]; field_simp; ring
  rw[e]; gcongr
 calc Ù (-(Y^2*u^2/4)) ≤ Ù (-x):=Ŏ.mpr (by linarith)
  _ ≤ 1/x:=𝓛 A
  _=_:=by rw[j]; field_simp
lemma ap8 (S:Finset ℕ) (W:∀ m∈S,1 ≤ m) {Y:ℝ} (hY:6 ≤ Y) {n:ℕ}
  (B:1 ≤ n):∑ m∈S,ϖ Y m n ≤ 3+18*n/Y:=by
 have P:0<Y:=by linarith
 have t6:(0:ℝ)<n:=by exact_mod_cast B
 set K:ℕ:=⌈4*(n:ℝ)/Y⌉₊ with hK
 have z:1 ≤ K:=Ὺ.mpr (by
  rw[hK]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
 have C:4*(n:ℝ)/Y ≤ K:=Ϡ _
 have U:(K:ℝ)<4*(n:ℝ)/Y+1:=ἳ (by positivity)
 have Z:(0:ℝ)<K:=by exact_mod_cast z
 set c:ℝ:=16*(n:ℝ)^2/Y^2 with G
 have R:∀ m∈S,ϖ Y m n ≤ 
   (if 2*n< m then 3/Y*((n:ℝ)^2*(1/(m:ℝ)^2)) else 0)+
   (if m ≤ 2*n∧m ≤ n+K∧n ≤ m+K then 1 else 0)+
   (if m ≤ 2*n∧n+K< m then c*(1/((m-n:ℕ):ℝ)^2) else 0)+
   (if m+K<n then c*(1/((n-m:ℕ):ℝ)^2) else 0):=by
  intro m O
  have J:=W m O
  by_cases E:2*n< m
  ·rw[ô E,ã (by omega),ã (by omega),ã (by omega)]
   have:=axm hY B E
   linarith
  rw[ã E]
  by_cases Q:m ≤ 2*n∧m ≤ n+K∧n ≤ m+K
  ·rw[ô Q,ã (by omega),ã (by omega)]
   have:=ap7 Y m n; linarith
  rw[ã Q]
  by_cases h3:n+K< m
  ·rw[ô ⟨by omega,h3⟩,ã (by omega)]
   have L:=an8 (m:=m) (n:=n) B (by omega) (by omega)
   have:=𝓳 P B (show 1 ≤ m-n by omega)
    (u:=Ñ m-Ñ n) (by
     refine L.trans (ὡ _))
   unfold ϖ; rw[G]; linarith
  ·have h4:m+K<n:=by omega
   rw[ã (by omega),ô h4]
   have L:=akf (m:=m) (n:=n) J (by omega)
   have:=𝓳 P B (show 1 ≤ n-m by omega)
    (u:=Ñ m-Ñ n) (by
     rw[ὂ]; exact L.trans (ὡ _))
   unfold ϖ; rw[G]; linarith
 refine (đ R).trans ?_
 simp only[ἁ, ←  ᾛ]
 have xp:∑ m∈S.filter (λ m ↦ 2*n< m),3/Y*((n:ℝ)^2*(1/(m:ℝ)^2))
    ≤  3/Y*((n:ℝ)^2*(1/(2*n:ℕ))):=by
  rw[ ←  Ħ, ←  Ħ]
  gcongr
  exact 𝖕 _ (2*n) (by omega) (λ k q ↦ (ú.mp q).2)
 have bcr:3/Y*((n:ℝ)^2*(1/(2*n:ℕ)))=3/2*(n/Y):=by
  push_cast; field_simp
 have yh:∑ m∈S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K),(1:ℝ) ≤ 2*K+1:=by
  rw[ķ,Ł,ĝ]
  have V:S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K) ⊆ Icc (n-K) (n+K):=by
   intro m O
   simp only[ú,ē] at O ⊢
   omega
  have:=Ž V
  rw[Ὤ] at this
  have:(S.filter (λ m ↦ m ≤ 2*n∧m ≤ n+K∧n ≤ m+K)).card ≤ 2*K+1:=by omega
  exact_mod_cast this
 have hup:∑ m∈S.filter (λ m ↦ m ≤ 2*n∧n+K< m),c*(1/((m-n:ℕ):ℝ)^2)
    ≤  c*(1/K):=by
  rw[ ←  Ħ]
  gcongr
  rw[ ←  py (f:=λ k:ℕ ↦ 1/(k:ℝ)^2) (g:=λ m ↦ m-n) (by
   intro a H b D A
   simp only[ῂ,Ἄ] at H D
   simp only at A
   omega)]
  apply 𝖕 _ K z
  intro k q
  simp only[Ŧ,ú] at q
  obtain ⟨m,⟨_,_,h⟩,rfl⟩:=q
  omega
 have T:∑ m∈S.filter (λ m ↦ m+K<n),c*(1/((n-m:ℕ):ℝ)^2)
    ≤  c*(1/K):=by
  rw[ ←  Ħ]
  gcongr
  rw[ ←  py (f:=λ k:ℕ ↦ 1/(k:ℝ)^2) (g:=λ m ↦ n-m) (by
   intro a H b D A
   simp only[ῂ,Ἄ] at H D
   simp only at A
   omega)]
  apply 𝖕 _ K z
  intro k q
  simp only[Ŧ,ú] at q
  obtain ⟨m,⟨_,h⟩,rfl⟩:=q
  omega
 have hcK:c*(1/K) ≤ 4*(n/Y):=by
  rw[G,ᾥ,ĕ Z]
  have:4*(n:ℝ)/Y*(4*(n/Y)) ≤ K*(4*(n/Y)):=
   ą C (by positivity)
  have e:16*(n:ℝ)^2/Y^2=4*(n:ℝ)/Y*(4*(n/Y)):=by field_simp; ring
  rw[e]; linarith
 have X:2*(K:ℝ)+1 ≤ 8*(n/Y)+3:=by
  have:(K:ℝ) ≤ 4*(n/Y)+1:=by
   have e:4*(n:ℝ)/Y=4*(n/Y):=by ring
   linarith
  linarith
 have M:18*(n:ℝ)/Y=18*(n/Y):=by ring
 rw[M]
 have:0 ≤ (n:ℝ)/Y:=by positivity
 linarith
lemma art {Y:ℝ} (j:0<Y) (u:ℝ):
  ∫ t:ℝ,cexp (-(1/(Y:ℂ)^2)*(t:ℂ)^2+(-(u:ℂ)*I)*t+0)=
   ((å π*Y*Ù (-(Y^2*u^2/4)):ℝ):ℂ):=by
 have k:(-(1/(Y:ℂ)^2)).re<0:=by
  have:(1/(Y:ℂ)^2)=((1/Y^2:ℝ):ℂ):=by push_cast; ring
  rw[this, ←  ofReal_neg,ð]
  have:0<1/Y^2:=by positivity
  linarith
 rw[integral_cexp_quadratic k]
 have z:(π:ℂ)/ -(-(1/(Y:ℂ)^2))=((π*Y^2:ℝ):ℂ):=by
  push_cast; field_simp
 have A:(1/2:ℂ)=((1/2:ℝ):ℂ):=by push_cast; ring
 rw[z,A, ←  𝕻 (by positivity), ←  Ἵ,
  Ὶ Ŗ.le,ϰ j.le]
 have B:(0:ℂ)-(-(u:ℂ)*I)^2/(4*-(1/(Y:ℂ)^2))=
   ((-(Y^2*u^2/4):ℝ):ℂ):=by
  push_cast
  have:(Y:ℂ)≠0:=by exact_mod_cast j.ne'
  field_simp
  rw[I_sq]; ring
 rw[B, ←  ou]
 push_cast; ring
noncomputable def ű (t:ℝ) (n:ℕ):ℂ:=cexp (-((t *Ñ n:ℝ):ℂ)*I)
lemma 𝓨 (S:Finset ℕ) (O:∀ n∈S,1 ≤ n) (b:ℕ → ℂ) {Y:ℝ}
  (hY:6 ≤ Y):
  ∫ t:ℝ,‖∑ n∈S,b n*ű t n‖^2*Ù (-(1/Y^2)*t^2) ≤ 
   å π*∑ n∈S,‖b n‖^2*(3*Y+18*n):=by
 have P:0<Y:=by linarith
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with X
 set E:ℝ → ℝ → ℂ:=λ u t ↦ 
  cexp (-(1/(Y:ℂ)^2)*(t:ℂ)^2+(-(u:ℂ)*I)*t+0) with N
 set G:ℕ → ℕ → ℝ:=λ m n ↦ å π*Y*ϖ Y m n with B
 have D:∀ u,Þ (E u):=by
  intro u
  have U:0<(1/(Y:ℂ)^2).re:=by
   have:(1/(Y:ℂ)^2)=((1/Y^2:ℝ):ℂ):=by push_cast; ring
   rw[this,ð]; positivity
  exact integrable_cexp_quadratic U _ _
 have K:∀ m n:ℕ,∫ t,E (Ñ m-Ñ n) t=(G m n:ℂ):=by
  intro m n
  simp only[N,B,ϖ]
  rw[art P]
 have Q:∀ t:ℝ,((‖∑ n∈S,b n*ű t n‖^2*w t:ℝ):ℂ)=
   ∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*E (Ñ m-Ñ n) t:=by
  intro t
  have e0:((‖∑ n∈S,b n*ű t n‖^2*w t:ℝ):ℂ)=
    (∑ n∈S,b n*ű t n)*(Ø ℂ) (∑ n∈S,b n*ű t n)*(w t:ℂ):=by
   rw[ῦ]; push_cast; ring
  rw[e0,Ἔ,ὕ,Ἱ]
  refine û rfl (λ m _ ↦ ?_)
  rw[Ἱ]
  refine û rfl (λ n _ ↦ ?_)
  simp only[N,X,ű,ὶ]
  rw[ ←  m2]
  have J:(Ø ℂ) (-((t *Ñ n:ℝ):ℂ)*I)=((t *Ñ n:ℝ):ℂ)*I:=by
   rw[ὶ,map_neg,lr,n1]; ring
  rw[J,ou]
  have L:b m*cexp (-((t *Ñ m:ℝ):ℂ)*I)*
    ((Ø ℂ) (b n)*cexp (((t *Ñ n:ℝ):ℂ)*I))*
    cexp ((-(1/Y^2)*t^2:ℝ):ℂ)=
    b m*(Ø ℂ) (b n)*(cexp (-((t *Ñ m:ℝ):ℂ)*I)*
     cexp (((t *Ñ n:ℝ):ℂ)*I)*cexp ((-(1/Y^2)*t^2:ℝ):ℂ)):=by ring
  rw[L, ←  ῐ, ←  ῐ]
  congr 2
  push_cast; ring
 have z:∫ t:ℝ,‖∑ n∈S,b n*ű t n‖^2*w t=
   (∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ)).re:=by
  have H:=(sn (μ:=Ė)
   (f:=λ t ↦ ‖∑ n∈S,b n*ű t n‖^2*w t))
  rw[integral_congr_ae (Ż Q)] at H
  rw[integral_finsetSum _ (λ m _ ↦ integrable_finsetSum _
   (λ n _ ↦ (D _).const_mul _))] at H
  have h2:∀ m∈S,∫ t,∑ n∈S,b m*(Ø ℂ) (b n)*E (Ñ m-Ñ n) t=
    ∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ):=by
   intro m _
   rw[integral_finsetSum _ (λ n _ ↦ (D _).const_mul _)]
   refine û rfl (λ n _ ↦ ?_)
   rw[ù,K]
  rw[û rfl h2] at H
  rw[H,o8]
 rw[z]
 have k:∀ m n,0 ≤ G m n:=λ m n ↦ by simp only[B,ϖ]; positivity
 have j:(∑ m∈S,∑ n∈S,b m*(Ø ℂ) (b n)*(G m n:ℂ)).re ≤ 
   ∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n:=by
  refine (ot _).trans ?_
  refine (ŀ _ _).trans (đ (λ m _ ↦ ?_))
  refine (ŀ _ _).trans (đ (λ n _ ↦ ?_))
  rw[ĉ,ĉ,Ἂ,Ĺ,Ě,
   ġ (k m n)]
  apply ą _ (k m n)
  nlinarith[ĩ (‖b m‖-‖b n‖)]
 have V:∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n=
   ∑ m∈S,‖b m‖^2*∑ n∈S,G n m:=by
  have J:∑ m∈S,∑ n∈S,(‖b m‖^2+‖b n‖^2)/2*G m n=
    (∑ m∈S,∑ n∈S,‖b m‖^2*G m n)/2+(∑ m∈S,∑ n∈S,‖b n‖^2*G m n)/2:=by
   rw[ϸ,ϸ, ←  ἁ]
   refine û rfl (λ m _ ↦ ?_)
   rw[ϸ,ϸ, ←  ἁ]
   refine û rfl (λ n _ ↦ by ring)
  have L:∑ m∈S,∑ n∈S,‖b n‖^2*G m n=∑ m∈S,∑ n∈S,‖b m‖^2*G m n:=by
   rw[ϱ]
   refine û rfl (λ m _ ↦ û rfl (λ n _ ↦ ?_))
   simp only[B]; rw[𝓑]
  rw[J,L]
  have T:∀ m∈S,∑ n∈S,‖b m‖^2*G m n=‖b m‖^2*∑ n∈S,G n m:=by
   intro m _
   rw[Ħ]
   refine û rfl (λ n _ ↦ ?_)
   simp only[B]; rw[𝓑]
  rw[û rfl T]; ring
 rw[V] at j
 refine j.trans ?_
 rw[Ħ]
 refine đ (λ m hm ↦ ?_)
 have Z:∑ n∈S,G n m ≤ å π*(3*Y+18*m):=by
  simp only[B]
  rw[ ←  Ħ]
  have:=ap8 S O hY (O m hm)
  calc å π*Y*∑ n∈S,ϖ Y n m ≤ å π*Y*(3+18*m/Y):=by
        gcongr
   _=å π*(3*Y+18*m):=by field_simp
 calc ‖b m‖^2*∑ n∈S,G n m ≤ ‖b m‖^2*(å π*(3*Y+18*m)):=
       î Z (by positivity)
  _=_:=by ring
end É
namespace É
open Complex Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
abbrev ad4:=@Å.ux
lemma ῲ {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ x∈Icc 1 Z,(x:ℝ)^(-σ) ≤ 1+1/(σ-1):=by
 have h:=ad4 (a:=σ-1) (by linarith) (Z+1)
 rw[show -(1+(σ-1))=-σ by ring] at h
 refine ī ?_ h
 apply Ŷ
 ·intro x j; simp only[ē,ŏ] at j ⊢; omega
 ·intro _ _ _; positivity
lemma ahx {n Z:ℕ} (hn:1 ≤ n) (j:n ≤ Z):
  n.divisors.card^2 ≤ (((Icc 1 Z ×ˢ Icc 1 Z) ×ˢ (Icc 1 Z ×ˢ Icc 1 Z)).filter
   (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)=n)).card:=by
 rw[sq, ←  ᾫ]
 have t6:n≠0:=by omega
 apply Ἕ (λ p ↦ ((į p.1 p.2,p.1/į p.1 p.2),
  (p.2/į p.1 p.2,n/Ἃ p.1 p.2)))
 ·intro p M
  simp only[Finset.coe_product,Set.mem_prod,ŉ,𝔷] at M
  obtain ⟨⟨H,-⟩,⟨hv,-⟩⟩:=M
  set u:=p.1; set v:=p.2
  have E:0<u:=𝔰 H (by omega)
  have C:0<v:=𝔰 hv (by omega)
  have k:0<į u v:=Nat.gcd_pos_of_pos_left _ E
  have z:į u v∣u:=pv u v
  have D:į u v∣v:= o4 u v
  have W:Ἃ u v∣n:=Nat.lcm_dvd H hv
  have K:0< Ἃ u v:=Nat.lcm_pos E C
  have B:u ≤ n:=ἵ (by omega) H
  have R:v ≤ n:=ἵ (by omega) hv
  have Q:Ἃ u v ≤ n:=ἵ (by omega) W
  have L:1 ≤ u/į u v:=(𝖊 k).mpr (ἵ E z)
  have U:1 ≤ v/į u v:=(𝖊 k).mpr (ἵ C D)
  have h3:1 ≤ n/Ἃ u v:=(𝖊 K).mpr Q
  have h4:u/į u v ≤ Z:=(Ὴ _ _).trans (B.trans j)
  have h5:v/į u v ≤ Z:=(Ὴ _ _).trans (R.trans j)
  have Y:n/Ἃ u v ≤ Z:=(Ὴ _ _).trans j
  have X:į u v ≤ Z:=(ἵ E z).trans (B.trans j)
  simp only[ῂ,Ň,ē,Ἄ]
  refine ⟨⟨⟨⟨k,X⟩,L,h4⟩,⟨U,h5⟩,h3,Y⟩, ?_⟩
  have J:u*(v/į u v)=Ἃ u v:=by
   rw[Ἃ,Nat.mul_div_assoc _ D]
  calc į u v*(u/į u v)*(v/į u v*(n/Ἃ u v))
    = (į u v*(u/į u v))*(v/į u v)*(n/Ἃ u v):=by ring
   _=Ἃ u v*(n/Ἃ u v):=by rw[ή z,J]
   _=n:=ή W
 ·intro p M q hq A
  simp only[ὰ] at A
  obtain ⟨⟨V,L⟩,U,-⟩:=A
  have G:p.1=į p.1 p.2*(p.1/į p.1 p.2):=
   (ή (pv _ _)).symm
  have O:p.2=į p.1 p.2*(p.2/į p.1 p.2):=
   (ή (o4 _ _)).symm
  have T:q.1=į q.1 q.2*(q.1/į q.1 q.2):=
   (ή (pv _ _)).symm
  have P:q.2=į q.1 q.2*(q.2/į q.1 q.2):=
   (ή (o4 _ _)).symm
  apply 𝕺
  ·calc p.1=į p.1 p.2*(p.1/į p.1 p.2):=G
    _=į q.1 q.2*(q.1/į q.1 q.2):=by rw[L,V]
    _=q.1:=T.symm
  ·calc p.2=į p.1 p.2*(p.2/į p.1 p.2):=O
    _=į q.1 q.2*(q.2/į q.1 q.2):=by rw[U,V]
    _=q.2:=P.symm
lemma Ů {n Z:ℕ} (z:1 ≤ n) (u:n ≤ Z):
  n.divisors.card ≤ ((Icc 1 Z ×ˢ Icc 1 Z).filter (λ q ↦ q.1*q.2=n)).card:=by
 apply Ἕ (λ x ↦ (x,n/x))
 ·intro x j
  simp only[ŉ,𝔷] at j
  obtain ⟨j,-⟩:=j
  have w:0<x:=𝔰 j (by omega)
  have k:x ≤ n:=ἵ (by omega) j
  simp only[ῂ,Ň,ē,Ἄ]
  refine ⟨⟨⟨by omega,by omega⟩,(𝖊 w).mpr k,
   (Ὴ _ _).trans u⟩,ή j⟩
 ·intro x _ y _ h
  simp only[ὰ] at h
  exact h.1
lemma 𝔃 {α:Type*} [DecidableEq α] (B:Finset α) (j:α → ℕ) (Z:ℕ)
  (z:∀ q∈B,1 ≤ j q) (f:ℕ → ℝ) (G:∀ n,0 ≤ f n):
  ∑ n∈Icc 1 Z,((B.filter (λ q ↦ j q=n)).card:ℝ)*f n ≤ ∑ q∈B,f (j q):=by
 have C:∑ n∈Icc 1 Z,((B.filter (λ q ↦ j q=n)).card:ℝ)*f n=
   ∑ q∈B.filter (λ q ↦ j q ≤ Z),f (j q):=by
  rw[ ←  ὢ (g:=j) (t:=Icc 1 Z) (by
   intro q k
   simp only[ú] at k
   exact ē.mpr ⟨z q k.1,k.2⟩)]
  refine û rfl (λ n A ↦ ?_)
  rw[ē] at A
  rw[û rfl (λ q k ↦ by rw[(ú.mp k).2]),
   ķ,Ł,ny]
  congr 2
  congr 1
  apply Finset.filter_congr
  intro q _
  constructor
  ·intro h; exact ⟨by omega,h⟩
  ·intro h; exact h.2
 rw[C]
 exact Ŷ (r7 _ _)
  (λ _ _ _ ↦ G _)
lemma ai1 {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ n∈Icc 1 Z,(n.divisors.card:ℝ)^2*(n:ℝ)^(-σ) ≤ (1+1/(σ-1))^4:=by
 set A:=Icc 1 Z
 set B:=(A ×ˢ A) ×ˢ (A ×ˢ A)
 set f:ℕ → ℝ:=λ x ↦ (x:ℝ)^(-σ) with H
 have j:∀ n,0 ≤ f n:=λ n ↦ by positivity
 have J:∑ n∈A,(n.divisors.card:ℝ)^2*f n ≤ 
   ∑ n∈A,((B.filter (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)=n)).card:ℝ)*f n:=by
  refine đ (λ n C ↦ ?_)
  rw[ē] at C
  apply ą _ (j n)
  exact_mod_cast ahx C.1 C.2
 have G:=𝔃 B (λ q ↦ q.1.1*q.1.2*(q.2.1*q.2.2)) Z (by
  intro q k
  simp only[B,A,Ň,ē] at k
  have:=ἴ (ἴ k.1.1.1 k.1.2.1) (ἴ k.2.1.1 k.2.2.1)
  simpa using this) f j
 have K:∑ q∈B,f (q.1.1*q.1.2*(q.2.1*q.2.2))=(∑ x∈A,f x)^4:=by
  have e:∀ a b c d:ℕ,f (a*b*(c*d))=f a*f b*(f c*f d):=by
   intro a b c d
   simp only[H]; push_cast
   rw[Ϝ (by positivity) (by positivity),Ϝ (by positivity)
    (by positivity),Ϝ (by positivity) (by positivity)]
  simp_rw[e]
  have E:∑ x∈A ×ˢ A,f x.1*f x.2=(∑ a∈A,f a)^2:=by
   rw[ἦ,sq,ὕ]
  rw[ἦ]
  have z:∑ x∈A ×ˢ A,∑ y∈A ×ˢ A,f x.1*f x.2*(f y.1*f y.2)=
    (∑ x∈A ×ˢ A,f x.1*f x.2)*(∑ y∈A ×ˢ A,f y.1*f y.2):=
   (ὕ _ _ _ _).symm
  rw[z,E]; ring
 have D:∑ x∈A,f x ≤ 1+1/(σ-1):=ῲ hσ Z
 have F:(∑ x∈A,f x)^4 ≤ (1+1/(σ-1))^4:=
  Ĉ (ŧ (λ x _ ↦ j x)) D 4
 calc _=∑ n∈A,(n.divisors.card:ℝ)^2*f n:=rfl
  _ ≤ _:=J.trans (G.trans (ϐ K |>.trans F))
lemma an9 {σ:ℝ} (hσ:1<σ) (Z:ℕ):
  ∑ n∈Icc 1 Z,(n.divisors.card:ℝ)*(n:ℝ)^(-σ) ≤ (1+1/(σ-1))^2:=by
 set A:=Icc 1 Z
 set B:=A ×ˢ A
 set f:ℕ → ℝ:=λ x ↦ (x:ℝ)^(-σ) with F
 have j:∀ n,0 ≤ f n:=λ n ↦ by positivity
 have G:∑ n∈A,(n.divisors.card:ℝ)*f n ≤ 
   ∑ n∈A,((B.filter (λ q ↦ q.1*q.2=n)).card:ℝ)*f n:=by
  refine đ (λ n z ↦ ?_)
  rw[ē] at z
  apply ą _ (j n)
  exact_mod_cast Ů z.1 z.2
 have E:=𝔃 B (λ q ↦ q.1*q.2) Z (by
  intro q k
  simp only[B,A,Ň,ē] at k
  have:=ἴ k.1.1 k.2.1
  simpa using this) f j
 have H:∑ q∈B,f (q.1*q.2)=(∑ x∈A,f x)^2:=by
  have e:∀ a b:ℕ,f (a*b)=f a*f b:=by
   intro a b; simp only[F]; push_cast
   rw[Ϝ (by positivity) (by positivity)]
  simp_rw[e]
  rw[ἦ,sq,ὕ]
 have C:∑ x∈A,f x ≤ 1+1/(σ-1):=ῲ hσ Z
 have D:(∑ x∈A,f x)^2 ≤ (1+1/(σ-1))^2:=
  Ĉ (ŧ (λ x _ ↦ j x)) C 2
 calc _=∑ n∈A,(n.divisors.card:ℝ)*f n:=rfl
  _ ≤ _:=G.trans (E.trans (ϐ H |>.trans D))
noncomputable def Ź (X n:ℕ):ℝ:=
 (∑ d∈(Icc 1 X).filter (·∣n),((μ d:ℤ):ℝ))-if n=1 then 1 else 0
noncomputable def ł (X:ℕ) (s:ℂ):ℂ:=∑ d∈Icc 1 X,((μ d:ℤ):ℂ)/(d:ℂ)^s
lemma acj (n:ℕ) (_:1 ≤ n):
  ∑ d∈n.divisors,((μ d:ℤ):ℝ)=if n=1 then 1 else 0:=by
 have h:=ĸ (λ f:ArithmeticFunction ℤ ↦ f n) moebius_mul_coe_zeta
 simp only[coe_mul_zeta_apply,one_apply] at h
 have:((∑ d∈n.divisors,μ d:ℤ):ℝ)=((if n=1 then 1 else 0:ℤ):ℝ):=by rw[h]
 push_cast at this
 rw[this]
lemma Ġ {X n:ℕ} (_:1 ≤ n) (j:n ≤ X):
  (Icc 1 X).filter (·∣n)=n.divisors:=by
 ext d
 simp only[ú,ē,𝔷]
 constructor
 ·rintro ⟨-,h⟩; exact ⟨h,by omega⟩
 ·rintro ⟨h,-⟩
  have k:0<d:=𝔰 h (by omega)
  exact ⟨⟨k,(ἵ (by omega) h).trans j⟩,h⟩
lemma ᾔ {X n:ℕ} (p:1 ≤ n) (k:n ≤ X):Ź X n=0:=by
 unfold Ź
 rw[Ġ p k,acj n p]; ring
lemma ᾓ {X n:ℕ} (B:1 ≤ X) (q:1 ≤ n):|Ź X n| ≤ n.divisors.card:=by
 by_cases A:n=1
 ·rw[ᾔ q (by omega)]; simp
 unfold Ź
 rw[ã A,Ϻ]
 refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
 have z:(Icc 1 X).filter (·∣n) ⊆ n.divisors:=by
  intro d k
  simp only[ú,ē,𝔷] at k ⊢
  exact ⟨k.2,by omega⟩
 calc ∑ d∈(Icc 1 X).filter (·∣n),|((μ d:ℤ):ℝ)| ≤ ∑ d∈(Icc 1 X).filter (·∣n),1:=
       đ (λ d _ ↦ by exact_mod_cast abs_moebius_le_one)
  _=((Icc 1 X).filter (·∣n)).card:=by simp
  _ ≤ n.divisors.card:=by exact_mod_cast Ž z
lemma 𝓷 {s:ℂ} (D:1<s.re) (X:ℕ):
  Î s*ł X s-1=∑' n:ℕ,(Ź X n:ℂ)/(n:ℂ)^s:=by
 have K:s≠0:=by intro h; rw[h] at D; simp at D; linarith
 have hsum:ä (λ m:ℕ ↦ 1/(m:ℂ)^s):=j7.mpr D
 rw[zeta_eq_tsum_one_div_nat_cpow D,ł,Ħ]
 have G:∀ d∈Icc 1 X,(∑' m:ℕ,1/(m:ℂ)^s)*(((μ d:ℤ):ℂ)/(d:ℂ)^s)=
   ∑' n:ℕ,(if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0):=by
  intro d G
  rw[ē] at G
  have J:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
  rw[ ←  tsum_mul_right]
  have hinj:𝔤 (λ m:ℕ ↦ d*m):=λ a b h ↦ by
   simpa [show d≠0 by omega] using h
  rw[ ←  hinj.tsum_eq (f:=λ n:ℕ ↦ if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0)]
  ·refine tsum_congr (λ m ↦ ?_)
   simp only[dvd_mul_right,if_true]
   push_cast
   rw[Complex.natCast_mul_natCast_cpow]
   field_simp
  ·intro n A
   simp only[nv,ne_eq,ite_eq_right_iff,Classical.not_imp] at A
   obtain ⟨k,rfl⟩:=A.1
   exact ⟨k,rfl⟩
 rw[û rfl G]
 have B:∀ d∈Icc 1 X,ä (λ n:ℕ ↦ 
   if d∣n then ((μ d:ℤ):ℂ)/(n:ℂ)^s else 0):=by
  intro d _
  refine q0 (g:=λ n:ℕ ↦ ‖1/(n:ℂ)^s‖) hsum.norm (λ n ↦ ?_)
  split_ifs
  ·rw[ᾮ,ĉ]
   have:‖((μ d:ℤ):ℂ)‖ ≤ 1:=by
    rw[𝕼]; exact_mod_cast abs_moebius_le_one
   calc _ ≤ 1*‖1/(n:ℂ)^s‖:=by gcongr
    _=_:=Œ _
  ·simp
 rw[ ←  Summable.tsum_finsetSum B]
 have H:(1:ℂ)=∑' n:ℕ,(if n=1 then (1:ℂ) else 0)/(n:ℂ)^s:=by
  rw[tsum_eq_single 1 (λ n A ↦ by simp[A])]; simp
 have E:ä (λ n:ℕ ↦ (if n=1 then (1:ℂ) else 0)/(n:ℂ)^s):=
  (hasSum_single 1 (λ n A ↦ by simp[A])).summable
 rw[H, ←  (summable_sum B).tsum_sub E]
 refine tsum_congr (λ n ↦ ?_)
 unfold Ź
 push_cast
 rw[sub_div,ϸ]
 congr 1
 ·rw[ᾛ]
 ·split_ifs <;> simp
end É
namespace É
open Complex Finset Metric MeasureTheory MeromorphicOn
open scoped Real
abbrev aco:=𝓾
abbrev ahy:=𝖕
noncomputable def ć (X:ℕ) (s:ℂ):ℂ:=Î s*ł X s-1
noncomputable def ñ (X:ℕ) (s:ℂ):ℂ:=1-ć X s^2
lemma 𝖌 (X:ℕ):ç ℂ (ł X):=by
 intro s
 unfold ł
 apply mj
 intro d A
 rw[ē] at A
 have k:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
 have q:(d:ℂ)^s≠0:=by
  rw[ΐ k]; exact Complex.exp_ne_zero _
 exact (nm _).div (ū.const_cpow (Or.inl k)) q
lemma xt (X:ℕ) {U:Set ℂ} (q:(1:ℂ)∉U):õ ℂ (ñ X) U:=by
 have g:IsOpen ({1}ᶜ:Set ℂ):=ᾁ
 have hd:à ℂ (ñ X) ({1}ᶜ:Set ℂ):=by
  intro s j
  have A:s≠1:=j
  apply ὼ
  unfold ñ ć
  exact (nm _).sub
   ((((𝔩 A).mul (𝖌 X s)).sub_const 1).pow 2)
 exact (hd.analyticOnNhd g).mono (λ z k ↦ by
  intro h; exact q (h ▸ k))
lemma a0n (X:ℕ) (s:ℂ):
  ñ X s=Î s*(ł X s*(2-Î s*ł X s)):=by
 unfold ñ ć; ring
lemma aoa {c:ℂ} {r R:ℝ} {g:ℂ → ℂ} (B:0<r) (K:r<R)
  (Q:õ ℂ g (Ò c R)) (D:g c≠0):
  (∑ᶠ u,(ş g (Ò c r) u:ℝ))*Ñ (R/r) ≤ 
   ῖ (λ z ↦ Ñ ‖g z‖) c R-Ñ ‖g c‖:=by
 have G:0<R:=B.trans K
 have j:0< |r|:=by rw[Ċ B]; exact B
 have C:|r|< |R|:=by rw[Ċ B,Ċ G]; exact K
 have agp:õ ℂ g (Ò c |R|):=by rw[Ċ G]; exact Q
 have L:=agp.circleAverage_log_norm G.ne' D
 have U:(𝔯 (λ u ↦ (ş g (Ò c r) u:ℝ))).Finite:=by
  apply ((ş g (Ò c r)).finiteSupport (Ü _ _)).subset
  intro u J
  simp only[nv,ne_eq,Int.cast_eq_zero] at J ⊢
  exact J
 rw[finsum_mul]
 have T:∑ᶠ u,(ş g (Ò c r) u:ℝ)*Ñ (R/r) ≤ 
   ∑ᶠ u,((ş g (Ò c |R|)) u)*Ñ (R*‖c-u‖⁻¹):=by
  rw[ ←  Ċ B]
  refine finsum_le_finsum' ?_ ?_ λ u ↦ ?_
  ·exact (ş g (Ò c |r|)).finiteSupport (Ü ..) |>.subset
    λ _ _ ↦ (by simp_all)
  ·exact (ş g (Ò c |R|)).finiteSupport (Ü ..) |>.subset
    λ _ _ ↦ (by simp_all)
  ·by_cases H:u∈Ò c |R|
   ·by_cases E:u∈Ò c |r|
    ·simp only[(agp.mono (í C.le)),E,
      AnalyticOnNhd.divisor_apply,agp,H]
     by_cases! h3:u=c
     ·rw[h3,(agp c (by simp)).analyticOrderAt_eq_zero.mpr D]
      simp
     simp +singlePass only[ ←  Real.log_abs]
     gcongr 2
     ·simp
     ·have:‖c-u‖≠0:=by simpa [ῃ] using h3.symm
      simpa [field,abs_div,j.trans C,dist_eq_norm'] using E
    ·simp only[E,not_false_eq_true,Function.locallyFinsuppWithin.apply_eq_zero_of_notMem,
      Int.cast_zero,þ]
     refine Ģ (mod_cast (AnalyticOnNhd.divisor_nonneg agp) u) ?_
     apply Real.log_abs _ ▸ ĵ
     simp only[á,dist_eq_norm',not_le] at H E
     have:‖c-u‖≠0:=(j.trans E).ne'
     simpa [field]
   ·have:u∉Ò c |r|:=by
     simp_all
     linarith
    simp[H,this]
 linarith
lemma afk (X:ℕ) {c:ℂ} {r R:ℝ} (J:r ≤ R)
  (h1:(1:ℂ)∉Ò c R) (hhc:ñ X c≠0):
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ u,(ş (ñ X) (Ò c r) u:ℝ):=by
 set B:=Ò c r with hB
 have h1B:(1:ℂ)∉B:=λ h ↦ h1 (í J h)
 have uq:{ρ:ℂ | Î ρ=0∧ρ∈B}.Finite:=by
  apply ((Ü c r).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,K⟩; exact ⟨K,h0⟩
 have hA:õ ℂ (ñ X) (Ò c R):=xt X h1
 have G:õ ℂ (ñ X) B:=hA.mono (í J)
 have Y:(𝔯 (λ u ↦ (ş (ñ X) B u:ℝ))).Finite:=by
  apply ((ş (ñ X) B).finiteSupport (Ü _ _)).subset
  intro u L
  simp only[nv,ne_eq,Int.cast_eq_zero] at L ⊢
  exact L
 rw[Ϛ _ uq]
 rw[k7 _ (s:=uq.toFinset ∪ Y.toFinset) (by
  intro u L; simp only[Finset.coe_union,rf]; exact Or.inr L)]
 have U:∀ u,0 ≤ (ş (ñ X) B u:ℝ):=λ u ↦ by
  exact_mod_cast (AnalyticOnNhd.divisor_nonneg G) u
 refine ī ?_ (Ŷ q5
  (λ u _ _ ↦ U u))
 refine đ (λ ρ K ↦ ?_)
 rw[Ğ] at K
 obtain ⟨zt,D⟩:=K
 have yd:ρ≠1:=λ h ↦ h1B (h ▸ D)
 rw[AnalyticOnNhd.divisor_apply G D]
 have axq:AnalyticAt ℂ Î ρ:=s5 ρ yd
 have hMA:AnalyticAt ℂ (ł X) ρ:=(𝖌 X).analyticAt ρ
 have hqA:AnalyticAt ℂ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ:=
  hMA.mul (analyticAt_const.sub (axq.mul hMA))
 have V:ñ X=Î*(λ s ↦ ł X s*(2-Î s*ł X s)):=
  funext (a0n X)
 have Q:Õ (ñ X) ρ=Õ Î ρ+
   Õ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ:=by
  rw[V]; exact o0 axq hqA
 have H:0 ≤ r:=by
  have:=mem_closedBall.mp D; exact dist_nonneg.trans this
 have j:Õ (ñ X) ρ≠⊤:=by
  apply hA.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c R).isPreconnected
   (ę (H.trans J)) (í J D)
  rw[(hA c (ę (H.trans J))).analyticOrderAt_eq_zero.mpr hhc]
  simp
 unfold Ï
 rw[Q] at j ⊢
 generalize Õ Î ρ=a at j ⊢
 generalize Õ (λ s ↦ ł X s*(2-Î s*ł X s)) ρ=b at j ⊢
 induction a using 𝖀 with
 | top=>simp at j
 | coe m=>
  induction b using 𝖀 with
  | top=>simp at j
  | coe k=>
   rw[ ←  ENat.natCast_add,ENat.toNat_natCast]
   simp only[ENat.map_natCast,WithTop.untop₀_coe]
   push_cast
   have:(0:ℝ) ≤ k:=by positivity
   linarith
lemma aob {X:ℕ} (D:1 ≤ X) {s:ℂ} (B:3 ≤ s.re):‖ć X s‖ ≤ 1/(X:ℝ):=by
 have K:1<s.re:=by linarith
 have J:s≠0:=by intro h; rw[h] at B; simp at B; linarith
 unfold ć
 rw[𝓷 K X]
 set g:ℕ → ℝ:=λ n ↦ if X<n then 1/(n:ℝ)^2 else 0 with C
 have q:∀ n:ℕ,‖(Ź X n:ℂ)/(n:ℂ)^s‖ ≤ g n:=by
  intro n
  simp only[C]
  split_ifs with h
  ·have A:1 ≤ n:=by omega
   have E:(0:ℝ)<n:=by exact_mod_cast A
   rw[ź,ó (by omega),Ĺ,Ě]
   have O:=ᾓ D A
   have P:(n.divisors.card:ℝ) ≤ n:=by exact_mod_cast Nat.card_divisors_le_self n
   have z:(n:ℝ)^(3:ℝ) ≤ (n:ℝ)^s.re:=
    ĺ (by exact_mod_cast A) B
   have H:(n:ℝ)^(3:ℝ)=(n:ℝ)^3:=by norm_cast
   rw[ħ (by positivity) (by positivity)]
   rw[H] at z
   nlinarith[Ķ E 2,Ķ E 3]
  ·rcases ό n with L | M
   ·subst L; simp[o7 J]
   ·rw[ᾔ M (by omega)]; simp
 have aoc:ä g:=by
  refine ὖ (λ n ↦ by simp only[C]; split_ifs <;> positivity)
   (λ n ↦ ?_) (Real.summable_one_div_nat_pow.mpr (by norm_num:1<2))
  simp only[C]; split_ifs
  ·exact ì
  ·positivity
 have hsum:ä (λ n:ℕ ↦ ‖(Ź X n:ℂ)/(n:ℂ)^s‖):=
  ὖ (λ _ ↦ ċ _) q aoc
 refine (ᾡ hsum).trans ((hsum.tsum_le_tsum q aoc).trans ?_)
 refine aoc.tsum_le_of_sum_le (λ F ↦ ?_)
 rw[ ←  ᾛ]
 exact ahy _ X D (λ k G ↦ (ú.mp G).2)
lemma 𝓦 (X:ℕ) {U:Set ℂ} (j:(1:ℂ)∉U):è (ć X) U:=by
 intro z g
 have k:z≠1:=λ h ↦ j (h ▸ g)
 unfold ć
 exact (((𝔩 k).continuousAt.mul
  (𝖌 X z).continuousAt).sub continuousAt_const).continuousWithinAt
lemma akh {X:ℕ} (T:2 ≤ X) {c:ℂ} {r R:ℝ} (K:0<r) (N:r<R)
  (L:(1:ℂ)∉Ò c R) (hc:3 ≤ c.re):
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},
      (Ï Î ρ:ℝ))*Ñ (R/r) ≤ 
   ῖ (λ z ↦ Ñ (1+‖ć X z‖^2)) c R+2/(X:ℝ)^2:=by
 have H:0<R:=K.trans N
 have hX0:(2:ℝ) ≤ X:=by exact_mod_cast T
 have P:=aob (by omega:1 ≤ X) hc
 have hx:‖ć X c‖^2 ≤ 1/(X:ℝ)^2:=by
  rw[ώ, ←  inv_pow, ←  ώ]; exact Ĉ (ċ _) P 2
 have hx4:1/(X:ℝ)^2 ≤ 1/4:=by
  rw[ħ (by positivity) (by norm_num)]; nlinarith
 have F:1-‖ć X c‖^2 ≤ ‖ñ X c‖:=by
  unfold ñ
  have:=qs (1:ℂ) (ć X c^2)
  rw[Č,ἲ] at this; linarith
 have E:ñ X c≠0:=by
  intro h; rw[h,Ἇ] at F; linarith
 have S:0 ≤ Ñ (R/r):=ĵ (by rw[Ĥ K]; linarith)
 have hZ:=afk X N.le L E
 have W:=aoa K N (xt X L) E
 have D:(1:ℂ)∉sphere c |R|:=by
  rw[Ċ H]; exact λ h ↦ L (sphere_subset_closedBall h)
 have u6:ῖ (λ z ↦ Ñ ‖ñ X z‖) c R ≤ 
   ῖ (λ z ↦ Ñ (1+‖ć X z‖^2)) c R:=by
  apply Real.circleAverage_mono
  ·apply MeromorphicOn.circleIntegrable_log_norm
   intro z V
   exact (xt X D z V).meromorphicAt
  ·apply ContinuousOn.circleIntegrable H.le
   have hc':=𝓦 X (U:=sphere c R)
    (by rw[Ċ H] at D; exact D)
   exact p3 (Ἢ.add (hc'.norm.pow 2))
    (λ z _ ↦ by positivity)
  ·intro z _
   by_cases Q:ñ X z=0
   ·rw[Q,Ἇ,Real.log_zero]; exact ĵ (by nlinarith[ċ (ć X z)])
   ·apply ĥ (Ἧ.mpr Q)
    unfold ñ
    refine (Ũ _ _).trans ?_
    rw[Č,ἲ]
 have bd8:-Ñ ‖ñ X c‖ ≤ 2/(X:ℝ)^2:=by
  set x:=‖ć X c‖^2 with Y
  have tp:0 ≤ x:=by positivity
  have G:0<1-x:=by linarith
  have h2:Ñ (1-x) ≤ Ñ ‖ñ X c‖:=ĥ G F
  have h3:=ἠ G
  have h4:-(2*x) ≤ 1-(1-x)⁻¹:=by
   rw[show 1-(1-x)⁻¹=-x/(1-x) by field_simp; ring]
   rw[Ĥ G]; nlinarith
  have:x ≤ 1/(X:ℝ)^2:=hx
  have e:2/(X:ℝ)^2=2*(1/(X:ℝ)^2):=by ring
  linarith
 calc (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧ρ∈Ò c r},
       (Ï Î ρ:ℝ))*Ñ (R/r)
    ≤  (∑ᶠ u,(ş (ñ X) (Ò c r) u:ℝ))*Ñ (R/r):=
       ą hZ S
  _ ≤ _:=W
  _ ≤ _:=by linarith
lemma 𝓭 (c:ℂ) (R θ:ℝ):(ü c R θ).im=c.im+R*ľ θ:=by
 simp[ü,Complex.exp_ofReal_mul_I_im]
lemma akj (c:ℂ) (R θ:ℝ):(ü c R θ).re=c.re+R*Ő θ:=by
 simp[ü,Complex.exp_ofReal_mul_I_re]
lemma agr {a1 a2 γ η:ℝ} (hη:0 ≤ η) (D:a1 ≤ γ-η) (C:γ+η ≤ a2):
  2*η ≤ ∫ x in a1..a2,(if |γ-x| ≤ η then (1:ℝ) else 0):=by
 have e:(λ x:ℝ ↦ if |γ-x| ≤ η then (1:ℝ) else 0)=
   Ύ (ż (γ-η) (γ+η)) (λ _ ↦ (1:ℝ)):=by
  funext x
  simp only[Ύ,Set.mem_Icc]
  congr 1
  apply propext
  rw[ö]; constructor <;> intro h <;> constructor <;> linarith[h.1,h.2]
 rw[e,ᾟ (by linarith),
  MeasureTheory.integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
  o5,ύ,ĝ]
 have B:Ἁ (γ-η) (γ+η) ⊆ ż (γ-η) (γ+η) ∩ Ἁ a1 a2:=by
  intro x k; exact ⟨⟨k.1.le,k.2⟩,⟨by linarith[k.1],by linarith[k.2]⟩⟩
 have z:=measure_mono (μ:=Ė) B
 rw[Real.volume_Ioc] at z
 have A:Ė (ż (γ-η) (γ+η) ∩ Ἁ a1 a2)≠⊤:=
  ne_top_of_le_ne_top (by rw[Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
   (measure_mono Set.inter_subset_left)
 have:=(ENNReal.ofReal_le_iff_le_toReal A).mp z
 rw[Measure.real]
 linarith
lemma afl {X:ℕ} (hX:2 ≤ X) {σ η r R a1 a2 Q:ℝ} (hη:0<η) (hr:0<r)
  (ze:r<R) (W:a1 ≤ a2) (N:∀ B∈ż a1 a2,R+2 ≤ |B|)
  (a4j:∀ B∈ż a1 a2,∀ ρ:ℂ,Î ρ=0 → σ ≤ ρ.re → 0<ρ.re → 
   |ρ.im-B| ≤ η → ρ∈Ò (3+B*I) r)
  (hQ:∀ θ:ℝ,∫ B in a1..a2,
   Ñ (1+‖ć X (ü (3+B*I) R θ)‖^2) ≤ Q):
  (∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η},
      (Ï Î ρ:ℝ))*(2*η)*Ñ (R/r) ≤ 
   Q+(a2-a1)*(2/(X:ℝ)^2):=by
 have hR:0<R:=hr.trans ze
 have Y:0<Ñ (R/r):=ϑ (by rw[Ά hr]; linarith)
 set Z:={ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η}
 have uq:Z.Finite:=by
  apply ((Ü (0:ℂ) (|a1|+|a2|+2)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,-,tu,adr,ahn⟩
  refine ⟨?_,h0⟩
  rw[á,Ί]
  have h1:ρ.re<1:=by
   by_contra h'; exact ὅ (not_lt.mp h') h0
  have:=Ἣ ρ
  rw[Ċ tu] at this
  have h2:|ρ.im| ≤ |a1|+|a2|:=by
   rw[ö]
   constructor
   ·linarith[𝕲 a1,Ŕ a2]
   ·linarith[ὡ a2,Ŕ a1]
  linarith
 set F:=uq.toFinset
 rw[Ϛ _ uq]
 set D:ℂ → ℝ → ℝ:=λ ρ x ↦ if |ρ.im-x| ≤ η then (1:ℝ) else 0 with H
 set Φ:ℝ → ℝ → ℝ:=λ B θ ↦ Ñ (1+‖ć X (ü (3+B*I) R θ)‖^2)
  with hΦ
 set A:ℝ → ℝ:=λ B ↦ ῖ (λ z ↦ Ñ (1+‖ć X z‖^2))
  (3+B*I) R with hA
 have axt:∀ B∈ż a1 a2,(1:ℂ)∉Ò (3+B*I) R:=by
  intro B V h
  rw[á,Ņ] at h
  have:=ň (1-(3+B*I))
  simp at this
  have:=N B V
  linarith
 have wu:∀ B∈ż a1 a2,
   ∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B ≤ 
    (A B+2/(X:ℝ)^2)/Ñ (R/r):=by
  intro B V
  have hc:=akh hX hr ze (axt B V) (c:=3+B*I) (by simp)
  rw[Ĥ Y]
  refine ī ?_ hc
  apply ą _ Y.le
  have a0o:{ρ:ℂ | Î ρ=0∧ρ∈Ò (3+B*I) r}.Finite:=by
   apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
   rintro ρ ⟨h0,E⟩; exact ⟨E,h0⟩
  rw[Ϛ _ a0o]
  have e:∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B=
    ∑ ρ∈F.filter (λ ρ ↦ |ρ.im-B| ≤ η),(Ï Î ρ:ℝ):=by
   rw[ᾛ]
   refine û rfl (λ ρ _ ↦ ?_)
   simp only[H]; split_ifs <;> simp
  rw[e]
  apply Ŷ
  ·intro ρ E
   simp only[ú,F,Ğ,Z,Ἄ] at E
   rw[Ğ]
   exact ⟨E.1.1,a4j B V ρ E.1.1 E.1.2.1 E.1.2.2.1 E.2⟩
  ·intro _ _ _; positivity
 have arw:∀ ρ:ℂ,Measurable (D ρ):=by
  intro ρ
  apply Measurable.ite _ qt qt
  exact measurableSet_le (by fun_prop) qt
 have P:∀ ρ:ℂ,ø (D ρ) Ė a1 a2:=by
  intro ρ
  refine (𝖅 (c:=(1:ℝ))).mono_fun' (arw ρ).aestronglyMeasurable
   (Ż (λ x ↦ ?_))
  simp only[H]; split_ifs <;> simp
 have acp:è (px Φ) (ż a1 a2 ×ˢ ż 0 (2*π)):=by
  have hcm:â (λ p:ℝ × ℝ ↦ ü (3+p.1*I) R p.2):=by
   unfold ü; fun_prop
  have wd:𝔦 (λ p:ℝ × ℝ ↦ ü (3+p.1*I) R p.2)
    (ż a1 a2 ×ˢ ż 0 (2*π)) ({1}ᶜ:Set ℂ):=by
   intro p hp h
   simp only[rq] at h
   have:=ĸ Complex.im h
   rw[𝓭] at this
   simp at this
   have hs:=sv p.2
   have hs2:=Real.sin_le_one p.2
   have hp1:=N p.1 (Set.mem_prod.mp hp).1
   rcases abs_cases p.1 with ⟨h1,_⟩ | ⟨h1,_⟩ <;> nlinarith
  have hf:=(𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hcm.continuousOn wd
  exact p3 (Ἢ.add (hf.norm.pow 2)) (λ p _ ↦ by positivity)
 have aje:Þ (px Φ)
   ((volume.restrict (Ἁ a1 a2)).prod (volume.restrict (Ἁ 0 (2*π)))):=by
  rw[Measure.prod_restrict, ←  Measure.volume_eq_prod]
  exact (acp.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (Set.prod_mono 𝖟 𝖟)
 have K:∀ B,A B=(2*π)⁻¹*∫ θ in Ἁ 0 (2*π),Φ B θ:=by
  intro B
  simp only[hA,Real.circleAverage_def,ύ]
  rw[ᾟ (by positivity)]
 have att:ø A Ė a1 a2:=by
  rw[m5 W]
  have:=aje.integral_prod_left
  simp only[px] at this
  refine (this.const_mul (2*π)⁻¹).congr (Ż (λ B ↦ ?_))
  simp only; rw[K]
 have bd9:∫ B in a1..a2,A B ≤ Q:=by
  rw[ᾟ W]
  simp_rw[K]
  rw[ov]
  have hsw:=MeasureTheory.integral_integral_swap aje
  rw[hsw]
  have hb:∀ θ,∫ B in Ἁ a1 a2,Φ B θ ≤ Q:=by
   intro θ
   have:=hQ θ
   rwa[ᾟ W] at this
  have h2:∫ θ in Ἁ 0 (2*π),∫ B in Ἁ a1 a2,Φ B θ ≤ 
    ∫ θ in Ἁ 0 (2*π),Q:=by
   apply MeasureTheory.integral_mono_of_nonneg
   ·exact Ż (λ θ ↦ MeasureTheory.setIntegral_nonneg
     measurableSet_Ioc (λ x _ ↦ ĵ
      (by nlinarith[ċ (ć X (ü (3+x*I) R θ))])))
   ·exact integrable_const Q
   ·exact Ż hb
  rw[o5,Real.volume_real_Ioc_of_le (by positivity),Ϻ,
   ύ] at h2
  calc (2*π)⁻¹*∫ θ in Ἁ 0 (2*π),∫ B in Ἁ a1 a2,Φ B θ
     ≤  (2*π)⁻¹*(2*π*Q):=î h2 (by positivity)
   _=Q:=by field_simp
 have axw:∑ ρ∈F,(Ï Î ρ:ℝ)*(2*η) ≤ 
   ∫ B in a1..a2,∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B:=by
  rw[intervalIntegral.integral_finsetSum (λ ρ _ ↦ (P ρ).const_mul _)]
  refine đ (λ ρ E ↦ ?_)
  rw[ὥ]
  apply î _ (by positivity)
  simp only[F,Ğ,Z,Ἄ] at E
  exact agr hη.le (by linarith[E.2.2.2.1]) (by linarith[E.2.2.2.2])
 have aus:ø
   (λ B ↦ ∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B) Ė a1 a2:=by
  have:=IntervalIntegrable.sum (μ:=Ė) (a:=a1) (b:=a2) F
   (λ ρ _ ↦ (P ρ).const_mul (Ï Î ρ:ℝ))
  refine this.congr ?_
  exact λ x _ ↦ by simp[pz]
 have L:∫ B in a1..a2,∑ ρ∈F,(Ï Î ρ:ℝ)*D ρ B ≤ 
   ∫ B in a1..a2,(A B+2/(X:ℝ)^2)/Ñ (R/r):=by
  apply ᾼ W aus
  ·exact (att.add 𝖅).div_const _
  ·exact wu
 have G:∫ B in a1..a2,(A B+2/(X:ℝ)^2)/Ñ (R/r)=
   ((∫ B in a1..a2,A B)+(a2-a1)*(2/(X:ℝ)^2))/Ñ (R/r):=by
  rw[pk,pl att 𝖅,
   intervalIntegral.integral_const,ύ]
 rw[G] at L
 have J:(∑ ρ∈F,(Ï Î ρ:ℝ))*(2*η)=
   ∑ ρ∈F,(Ï Î ρ:ℝ)*(2*η):=Ἱ _ _ _
 rw[J]
 have h3:=axw.trans L
 rw[Ĥ Y] at h3
 linarith
end É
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
lemma ŕ {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]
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
namespace É
open Complex Finset Metric MeasureTheory
open scoped Real
noncomputable def Ĭ (X:ℕ) (Y:ℝ) (s:ℂ):ℂ:=
 (Ð s*ł X s-(s-1))/(s+1)*cexp (s^2/(Y:ℂ)^2)
lemma ᾉ {X:ℕ} {Y:ℝ} {s:ℂ} (j:s≠1):
  Ĭ X Y s=(s-1)/(s+1)*ć X s*cexp (s^2/(Y:ℂ)^2):=by
 unfold Ĭ ć
 rw[Ê.ŕ j]
 ring
lemma 𝖑 (X:ℕ) (Y:ℝ) {s:ℂ} (k:-1<s.re):
  ë ℂ (Ĭ X Y) s:=by
 have f:s+1≠0:=by
  intro h; have:=ĸ Ἲ h; simp at this; linarith
 have h1:ë ℂ (λ s ↦ Ð s*ł X s-(s-1)) s:=
  ((Ξ s).mul (𝖌 X s)).sub
   (ū.sub_const 1)
 have g:ë ℂ (λ s:ℂ ↦ s+1) s:=ū.add_const 1
 have j:ë ℂ (λ s:ℂ ↦ cexp (s^2/(Y:ℂ)^2)) s:=
  ((ū.pow 2).div_const _).cexp
 exact (h1.div g f).mul j
lemma 𝖚 (Y:ℝ) (s:ℂ):
  ‖cexp (s^2/(Y:ℂ)^2)‖=Ù ((s.re^2-s.im^2)/Y^2):=by
 rw[p5]
 congr 1
 have:s^2/(Y:ℂ)^2=s^2*((1/Y^2:ℝ):ℂ):=by push_cast; ring
 rw[this,Complex.mul_re,o8,Complex.ofReal_im,ê,Ϻ]
 simp[sq]
 ring
lemma 𝖘 {s:ℂ} (j:0 ≤ s.re):‖s-1‖ ≤ ‖s+1‖:=by
 have f:‖s-1‖^2=(s.re-1)^2+s.im^2:=by
  rw[ ←  𝔶,Ή]; simp; ring
 have d:‖s+1‖^2=(s.re+1)^2+s.im^2:=by
  rw[ ←  𝔶,Ή]; simp; ring
 have:‖s-1‖^2 ≤ ‖s+1‖^2:=by rw[f,d]; nlinarith
 exact (ὄ (ċ _) (ċ _) (by norm_num)).mp this
lemma 𝓚 {X:ℕ} {s:ℂ} (k:0 ≤ s.re):‖ł X s‖ ≤ X:=by
 unfold ł
 refine (ŀ _ _).trans ?_
 have:∀ d∈Icc 1 X,‖((Ἤ d:ℤ):ℂ)/(d:ℂ)^s‖ ≤ 1:=by
  intro d j
  rw[ē] at j
  rw[ź,ó (by omega),𝕼]
  have z:(1:ℝ) ≤ (d:ℝ)^s.re:=Ἠ (by exact_mod_cast j.1) k
  have q:|((Ἤ d:ℤ):ℝ)| ≤ 1:=by
   exact_mod_cast 𝔧
  rw[ō (by linarith)]; linarith
 refine (đ this).trans ?_
 simp
lemma ah1 {X:ℕ} {Y:ℝ} {s:ℂ} (q:0 ≤ s.re) (A:s.re ≤ 4)
  (k:1 ≤ |s.im|):
  ‖Ĭ X Y s‖ ≤ (40*X*s.im^2+1)*Ù ((s.re^2-s.im^2)/Y^2):=by
 have x:s≠1:=by intro h; rw[h] at k; simp at k; linarith
 have z:0<‖s+1‖:=Ἧ.mpr (by
  intro h; have:=ĸ Ἲ h; simp at this; linarith)
 unfold Ĭ
 rw[ĉ,𝖚,ź]
 gcongr
 rw[ĕ z]
 rw[Ê.ŕ x]
 have ñ:=Ê.𝖙 (s:=s) (by linarith) A k
 have C:=𝓚 (X:=X) q
 have B:=𝖘 q
 calc ‖(s-1)*Î s*ł X s-(s-1)‖
    ≤  ‖s-1‖*‖Î s‖*‖ł X s‖+‖s-1‖:=by
       refine (Ũ _ _).trans ?_; rw[ĉ,ĉ]
  _ ≤ ‖s-1‖*(40*s.im^2)*X+‖s-1‖:=by gcongr
  _=(40*X*s.im^2+1)*‖s-1‖:=by ring
  _ ≤ (40*X*s.im^2+1)*‖s+1‖:=by gcongr
lemma y2 (X:ℕ) {Y:ℝ} (hY:1 ≤ Y):
  ∃ K:ℝ,0 ≤ K∧∀ s:ℂ,1/4 ≤ s.re → s.re ≤ 2 → 
   ‖Ĭ X Y s‖^2 ≤ K*Ù (-(s.im^2/Y^2)):=by
 have U:0<Y:=by linarith
 set G:Set ℂ:=(ż (1/4:ℝ) 2) ×ℂ (ż (-1:ℝ) 1) with hKc
 have a4r:IsCompact G:=isCompact_Icc.reProdIm isCompact_Icc
 have V:è (Ĭ X Y) G:=by
  intro z ñ
  have:z.re∈ż (1/4:ℝ) 2:=(r9.mp ñ).1
  exact (𝖑 X Y (by linarith[this.1])).continuousAt.continuousWithinAt
 obtain ⟨j,Q⟩:=a4r.exists_bound_of_continuousOn V
 set B:ℝ:=(40*X+1)*Ù (4/Y^2) with hB
 refine ⟨max (j^2*Ù 1) (B^2*(2*Y^4+1)*2),le_max_of_le_left (by positivity),
  λ s h1 h2 ↦ ?_⟩
 rcases ų (|s.im|) 1 with J | J
 ·have H:s∈G:=r9.mpr ⟨⟨h1,h2⟩,abs_le.mp J⟩
  have k:=Q s H
  have bea:0 ≤ j:=(ċ _).trans k
  have xm:Ù (-1) ≤ Ù (-(s.im^2/Y^2)):=by
   apply Ŏ.mpr
   have:s.im^2 ≤ 1:=by rw[ ←  é]; nlinarith[Ŕ s.im]
   have:s.im^2/Y^2 ≤ 1:=by
    rw[ō (by positivity)]; nlinarith
   linarith
  calc ‖Ĭ X Y s‖^2 ≤ j^2:=Ĉ (ċ _) k 2
   _=j^2*Ù 1*Ù (-1):=by rw[ϋ, ←  Į]; simp
   _ ≤ j^2*Ù 1*Ù (-(s.im^2/Y^2)):=by gcongr
   _ ≤ _:=by gcongr; exact ğ _ _
 ·have k:=ah1 (X:=X) (Y:=Y) (by linarith) (by linarith) J.le
  set t:=s.im
  have Z:1 ≤ t^2:=by rw[ ←  é]; nlinarith
  have hE:Ù ((s.re^2-t^2)/Y^2) ≤ 
    Ù (4/Y^2)*Ù (-(t^2/Y^2)):=by
   rw[ ←  Į]; apply Ŏ.mpr
   have:s.re^2 ≤ 4:=by nlinarith
   rw[show 4/Y^2+-(t^2/Y^2)=(4-t^2)/Y^2 by ring]
   gcongr
  have hX:(40*X*t^2+1) ≤ (40*X+1)*t^2:=by nlinarith[Ĝ (α:=ℝ) X]
  have hF:‖Ĭ X Y s‖ ≤ B*(t^2*Ù (-(t^2/Y^2))):=by
   calc ‖Ĭ X Y s‖ ≤ (40*X*t^2+1)*Ù ((s.re^2-t^2)/Y^2):=k
    _ ≤ ((40*X+1)*t^2)*(Ù (4/Y^2)*Ù (-(t^2/Y^2))):=by
        gcongr
    _=_:=by rw[hB]; ring
  have hq:(t^2*Ù (-(t^2/Y^2)))^2 ≤ 
    (2*Y^4+1)*2*Ù (-(t^2/Y^2)):=by
   set x:=t^2/Y^2 with L
   have tp:0 ≤ x:=by positivity
   have hq1:x^2 ≤ 2*Ù x:=by
    have:=Real.quadratic_le_exp_of_nonneg tp; nlinarith
   have D:Ù (-x)*Ù x=1:=by rw[ ←  Į]; simp
   have beb:0<Ù (-x):=ĳ _
   have N:t^4=Y^4*x^2:=by rw[L]; field_simp
   have h4:t^4*Ù (-x) ≤ 2*Y^4:=by
    rw[N]
    have:x^2*Ù (-x) ≤ 2:=by
     calc x^2*Ù (-x) ≤ 2*Ù x*Ù (-x):=by gcongr
      _=2:=by rw[ϋ,Ŵ (Ù x),D,ĝ]
    nlinarith[ἶ U.le 4]
   calc (t^2*Ù (-x))^2=(t^4*Ù (-x))*Ù (-x):=by ring
    _ ≤ (2*Y^4)*Ù (-x):=by gcongr
    _ ≤ _:=by nlinarith[ἶ U.le 4]
  calc ‖Ĭ X Y s‖^2 ≤ (B*(t^2*Ù (-(t^2/Y^2))))^2:=
        Ĉ (ċ _) hF 2
   _=B^2*(t^2*Ù (-(t^2/Y^2)))^2:=by ring
   _ ≤ B^2*((2*Y^4+1)*2*Ù (-(t^2/Y^2))):=by gcongr
   _=B^2*(2*Y^4+1)*2*Ù (-(t^2/Y^2)):=by ring
   _ ≤ _:=by gcongr; exact ļ _ _
end É
namespace É
open Complex Finset Metric MeasureTheory
open scoped Real
lemma akl {Y:ℝ} (E:3 ≤ Y) (t:ℝ):
  (|t|+3)^((33:ℝ)/100)*Ù (-(t^2/Y^2)) ≤ (2*Y)^((33:ℝ)/100):=by
 have B:0<Y:=by linarith
 have j:Ù (-(t^2/Y^2)) ≤ 1:=by
  rw[ῤ]; have:0 ≤ t^2/Y^2:=by positivity
  linarith
 rcases ų (|t|) Y with D | D
 ·have A:(|t|+3)^((33:ℝ)/100) ≤ (2*Y)^((33:ℝ)/100):=
   ϲ (by positivity) (by linarith) (by norm_num)
  calc _ ≤ (2*Y)^((33:ℝ)/100)*1:=by
        apply Ď A j (by positivity) (by positivity)
   _=_:=ĝ _
 ·set x:=|t|/Y with q
  have C:1<x:=by rw[q,Ά B]; linarith
  have z:t^2/Y^2=x^2:=by rw[q,ἀ,é]
  have A:|t|+3 ≤ 2*Y*x:=by
   have e:2*Y*x=2*|t|:=by rw[q]; field_simp
   rw[e]; linarith
  have F:(|t|+3)^((33:ℝ)/100) ≤ (2*Y)^((33:ℝ)/100)*x:=by
   calc (|t|+3)^((33:ℝ)/100) ≤ (2*Y*x)^((33:ℝ)/100):=
         ϲ (by positivity) A (by norm_num)
    _ = (2*Y)^((33:ℝ)/100)*x^((33:ℝ)/100):=
        Ϝ (by positivity) (by linarith)
    _ ≤ (2*Y)^((33:ℝ)/100)*x^(1:ℝ):=by
        gcongr
        ·exact C.le
        ·norm_num
    _=_:=by rw[Ϸ]
  have G:x*Ù (-(x^2)) ≤ 1:=by
   rw[ὸ, ←  ᾃ,ō (ĳ _)]
   have:=ϓ (x^2)
   nlinarith
  rw[z]
  calc (|t|+3)^((33:ℝ)/100)*Ù (-(x^2))
     ≤  (2*Y)^((33:ℝ)/100)*x*Ù (-(x^2)):=by gcongr
   _=(2*Y)^((33:ℝ)/100)*(x*Ù (-(x^2))):=by ring
   _ ≤ (2*Y)^((33:ℝ)/100)*1:=by gcongr
   _=_:=ĝ _
lemma aep (t:ℝ) (n:ℕ):æ (-Ý (t/(2*π)) n)=ű t n:=by
 unfold æ Ý ű
 congr 1
 push_cast
 field_simp
lemma 𝓬 (X:ℕ) (t:ℝ):
  ł X ((1/2:ℂ)+t *I)=
   ∑ n∈Icc 1 X,(((Ἤ n:ℤ):ℝ)*(1/å n):ℝ)*ű t n:=by
 unfold ł
 refine û rfl (λ n j ↦ ?_)
 rw[ē] at j
 rw[ᾮ,ῳ j.1,aep]
 push_cast; ring
lemma z0 {Y:ℝ} (d:0<Y) (c:ℝ) (f:1 ≤ c):
  ∫ t:ℝ,Ù (-(c/Y^2)*t^2) ≤ 2*Y:=by
 rw[integral_gaussian]
 have:π/(c/Y^2) ≤ (2*Y)^2:=by
  rw[𝔱,ĕ (by positivity)]
  have:=ᾜ
  nlinarith[ĩ Y]
 calc å (π/(c/Y^2)) ≤ å ((2*Y)^2):=ϝ this
  _=2*Y:=ϰ (by linarith)
lemma ah3 (criticalBound : Fleet687.Analysis.CriticalGrowth) :∃ K:ℝ,0 ≤ K∧∀ (X:ℕ) (Y:ℝ),1 ≤ X → 6 ≤ Y → 
  ģ (Ĭ X Y) (1/2) ≤ 
   K*((2*Y)^((33:ℝ)/100)*(3*Y*(1+Ñ X)+18*X)+Y):=by
 obtain ⟨D,bec,hKz⟩:=criticalBound
 refine ⟨8*å π*D^2+4,by positivity,λ X Y hX hY ↦ ?_⟩
 have xd:0<Y:=by linarith
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with hw
 set B:ℝ → ℂ:=λ t ↦ ∑ n∈Icc 1 X,
  (((Ἤ n:ℤ):ℝ)*(1/å n):ℝ)*ű t n with hMt
 have wu:∀ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2 ≤ 
   2*(2*D^2*(2*Y)^((33:ℝ)/100)*(‖B t‖^2*w t))+
    2*(2*Ù (-(2/Y^2)*t^2)):=by
  intro t
  set s:ℂ:=((1/2:ℝ):ℂ)+t *I with N
  have O:s.re=1/2:=by simp[N]
  have afi:s.im=t:=by simp[N]
  have uu:s≠1:=by intro h; have:=ĸ Ἲ h; rw[O] at this; simp at this
  rw[ᾉ uu,ĉ,ĉ,𝖚,O,afi,ź]
  have w0:(s+1).re=3/2:=by rw[Complex.add_re,O]; norm_num
  have tj:0<‖s+1‖:=Ἧ.mpr (λ h ↦ by rw[h] at w0; norm_num at w0)
  have ary:‖s-1‖/‖s+1‖ ≤ 1:=by
   rw[ō tj]
   exact 𝖘 (by rw[O]; norm_num)
  have V:ł X s=B t:=by
   rw[N,show B t=ł X ((1/2:ℂ)+t *I) from (𝓬 X t).symm]
   congr 1; push_cast; ring
  have zv:‖ć X s‖^2 ≤ 2*(‖Î s‖^2*‖B t‖^2)+2:=by
   unfold ć
   rw[V]
   have:=Ũ (Î s*B t) 1
   rw[ĉ,Č] at this
   nlinarith[ċ (Î s*B t-1),ċ (Î s),
    ċ (B t),ĩ (‖Î s‖*‖B t‖-1)]
  have ñ:‖Î s‖ ≤ D*(|t|+3)^((33:ℝ)/200):=by
   have:=hKz t
   rwa[show ((1/2:ℂ)+t *I)=s by rw[N]; push_cast; ring] at this
  have hz2:‖Î s‖^2 ≤ D^2*(|t|+3)^((33:ℝ)/100):=by
   have:=Ĉ (ċ _) ñ 2
   rw[ŝ, ←  ϊ ((|t|+3)^((33:ℝ)/200)), ←  Ε
    (by positivity)] at this
   norm_num at this ⊢
   exact this
  have hE:Ù (((1/2)^2-t^2)/Y^2)^2 ≤ 2*Ù (-(2/Y^2)*t^2):=by
   rw[ ←  Ο]
   have:((2:ℕ):ℝ)*(((1/2)^2-t^2)/Y^2)=1/(2*Y^2)+(-(2/Y^2)*t^2):=by
    push_cast; field_simp; ring
   rw[this,Į]
   gcongr
   have hl2:=ὠ
   have h72:1/(2*Y^2) ≤ Ñ 2:=by
    have:1/(2*Y^2) ≤ 1/72:=by
     rw[ħ (by positivity) (by norm_num)]; nlinarith
    linarith
   calc Ù (1/(2*Y^2)) ≤ Ù (Ñ 2):=Ŏ.mpr h72
    _=2:=ϛ (by norm_num)
  have hW:=akl (by linarith:(3:ℝ) ≤ Y) t
  have hw2:Ù (-(2/Y^2)*t^2)=Ù (-(t^2/Y^2))*w t:=by
   rw[hw, ←  Į]; congr 1; ring
  set E2:=Ù (-(2/Y^2)*t^2)
  have hE2:0 ≤ E2:=by positivity
  calc (‖s-1‖/‖s+1‖*‖ć X s‖*Ù (((1/2)^2-t^2)/Y^2))^2
     ≤  (1*‖ć X s‖*Ù (((1/2)^2-t^2)/Y^2))^2:=by gcongr
   _=‖ć X s‖^2*Ù (((1/2)^2-t^2)/Y^2)^2:=by ring
   _ ≤ (2*(D^2*(|t|+3)^((33:ℝ)/100)*‖B t‖^2)+2)*(2*E2):=by
       have a4s:‖ć X s‖^2 ≤ 2*(D^2*(|t|+3)^((33:ℝ)/100)*‖B t‖^2)+2:=by
        have:=ą hz2 (ĩ ‖B t‖)
        linarith
       exact Ď a4s hE (by positivity) (by positivity)
   _ = 2 * (2*D^2*(((|t|+3)^((33:ℝ)/100)*Ù (-(t^2/Y^2)))*
         (‖B t‖^2*w t)))+2*(2*E2):=by rw[hw2]; ring
   _ ≤ _:=by
       have h:=ą hW (by positivity:(0:ℝ) ≤ ‖B t‖^2*w t)
       have h2:=î h (by positivity:(0:ℝ) ≤ 2*(2*D^2))
       linarith
 have ax0:Þ (λ t ↦ ‖B t‖^2*w t):=by
  have Z:∀ t,‖B t‖^2 ≤ (X:ℝ)^2:=by
   intro t
   apply Ĉ (ċ _)
   rw[show B t=ł X ((1/2:ℂ)+t *I) from (𝓬 X t).symm]
   exact 𝓚 (by simp)
  refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul
   ((X:ℝ)^2)) ?_ (Ż (λ t ↦ ?_))
  ·apply kk
   simp only[hMt,hw,ű]
   fun_prop
  ·rw[Ě,ġ (by positivity)]
   simp only[hw]
   exact ą (Z t) (by positivity)
 have a0q:Þ (λ t:ℝ ↦ Ù (-(2/Y^2)*t^2)):=
  Ῑ (by positivity)
 obtain ⟨K,ya,hK⟩:=y2 X (by linarith:(1:ℝ) ≤ Y)
 have a0r:Þ (λ t:ℝ ↦ ‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2):=by
  refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul K)
   ?_ (Ż (λ t ↦ ?_))
  ·apply kk
   apply Continuous.pow
   apply Continuous.norm
   have:â (λ t:ℝ ↦ ((1/2:ℝ):ℂ)+t *I):=by fun_prop
   exact ma.mpr (λ t ↦ (𝖑 X Y (by simp; norm_num)).continuousAt.comp
    this.continuousAt)
  ·rw[Ě,ġ (by positivity)]
   have:=hK ((1/2:ℝ)+t *I) (by simp; norm_num) (by simp; norm_num)
   simp only[add_im,ā,mul_im,ð,I_im,ĝ,I_re,ê,ŵ,
    ϟ] at this
   calc _ ≤ K*Ù (-(t^2/Y^2)):=this
    _=_:=by congr 2; ring
 have hmv:=𝓨 (Icc 1 X) (λ n U ↦ (ē.mp U).1)
  (λ n ↦ ((((Ἤ n:ℤ):ℝ)*(1/å n):ℝ):ℂ)) hY
 have bed:∫ t,‖B t‖^2*w t ≤ å π*(3*Y*(1+Ñ X)+18*X):=by
  refine hmv.trans ?_
  apply î _ (ϒ _)
  have hb:∀ n∈Icc 1 X,‖((((Ἤ n:ℤ):ℝ)*(1/å n):ℝ):ℂ)‖^2*
    (3*Y+18*n) ≤ 3*Y*(1/(n:ℝ))+18:=by
   intro n U
   rw[ē] at U
   have t6:(0:ℝ)<n:=by exact_mod_cast U.1
   rw[Ĺ,Ě,é,ŝ,ἀ,ᾞ,
    ᾲ t6.le]
   have hmu:(((Ἤ n:ℤ):ℝ))^2 ≤ 1:=by
    have:=𝔧 (n:=n)
    have h':|((Ἤ n:ℤ):ℝ)| ≤ 1:=by exact_mod_cast this
    nlinarith[Ŕ ((Ἤ n:ℤ):ℝ),é ((Ἤ n:ℤ):ℝ)]
   calc _ ≤ 1*(1/(n:ℝ))*(3*Y+18*n):=by gcongr
    _=3*Y*(1/(n:ℝ))+18:=by field_simp
  refine (đ hb).trans (le_of_eq_of_le (by rw[ἁ,
    ←  Ħ,ķ,Ὤ,Ł]) ?_)
  have hH:∑ n∈Icc 1 X,1/(n:ℝ) ≤ 1+Ñ X:=by
   have h:=nb X
   have e:((č X:ℚ):ℝ)=∑ n∈Icc 1 X,1/(n:ℝ):=by
    rw[č, ←  Ὡ,ᾅ]
    push_cast
    refine û (by simp) (λ i _ ↦ ?_)
    ring
   rw[ ←  e]; exact_mod_cast h
  simp only[oo]
  nlinarith
 set C:=2*D^2*(2*Y)^((33:ℝ)/100) with hC
 have hI1:Þ (λ t ↦ 2*(C*(‖B t‖^2*w t))):=(ax0.const_mul C).const_mul 2
 have J:Þ (λ t:ℝ ↦ 2*(2*Ù (-(2/Y^2)*t^2))):=
  (a0q.const_mul 2).const_mul 2
 have G:∫ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2 ≤ 
   ∫ t:ℝ,(2*(C*(‖B t‖^2*w t))+2*(2*Ù (-(2/Y^2)*t^2))):=
  integral_mono a0r (hI1.add J) wu
 rw[integral_add hI1 J] at G
 simp only[ù] at G
 have hg:=z0 xd 2 (by norm_num)
 have hL:ģ (Ĭ X Y) (1/2)=∫ t:ℝ,‖Ĭ X Y ((1/2:ℝ)+t *I)‖^2:=by
  unfold ģ; push_cast; rfl
 rw[hL]
 refine G.trans ?_
 have hP:0 ≤ (2*Y)^((33:ℝ)/100):=by positivity
 have hS:=ϒ π
 have a0s:0 ≤ Ñ X:=rh X
 calc 2*(2*D^2*(2*Y)^((33:ℝ)/100)*∫ t,‖B t‖^2*w t)+
       2*(2*∫ t:ℝ,Ù (-(2/Y^2)*t^2))
   ≤ 2 * (2*D^2*(2*Y)^((33:ℝ)/100)*
       (å π*(3*Y*(1+Ñ X)+18*X)))+2*(2*(2*Y)):=by
       gcongr
  _ = (4*å π*D^2)*((2*Y)^((33:ℝ)/100)*(3*Y*(1+Ñ X)+18*X))
        + 8*Y:=by ring
  _ ≤ _:=by
      have hQ:0 ≤ (2*Y)^((33:ℝ)/100)*(3*Y*(1+Ñ X)+18*X):=by positivity
      have bee:1 ≤ å π:=by
       rw[show (1:ℝ)=å 1 by simp]
       exact ϝ (by linarith[ᾝ])
      have hk:1 ≤ D^2:=by nlinarith
      have h1:4*å π*D^2 ≤ 8*å π*D^2+4:=by nlinarith
      have h2:8 ≤ 8*å π*D^2+4:=by nlinarith
      nlinarith[ą h1 hQ,ą h2 xd.le]
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma aqh {n:ℕ} (z:1 ≤ n) (u t:ℝ):
  1/(n:ℂ)^((u:ℂ)+t *I)=(((n:ℝ)^(-u):ℝ):ℂ)*ű t n:=by
 have k:(0:ℝ)<n:=by exact_mod_cast z
 have j:(n:ℂ)≠0:=by exact_mod_cast k.ne'
 rw[ᾯ _ _ j]
 have B:(n:ℂ)^(u:ℂ)=(((n:ℝ)^u:ℝ):ℂ):=by
  rw[𝕻 k.le]; push_cast; rfl
 have A:(n:ℂ)^((t:ℂ)*I)=ϙ (((t *Ñ n:ℝ):ℂ)*I):=by
  rw[ΐ j,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
    ←  ῗ k.le]
  congr 1; push_cast; ring
 rw[B,A,Ἶ k.le]
 unfold ű
 have D:((((n:ℝ)^u:ℝ)):ℂ)≠0:=by
  exact_mod_cast (Ἆ k u).ne'
 rw[neg_mul,Complex.exp_neg]
 push_cast
 field_simp
lemma 𝓞 {X:ℕ} (hX:1 ≤ X) {Y:ℝ} (hY:6 ≤ Y) {u:ℝ} (hu:1<u):
  Þ (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2))∧
  ∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2) ≤ 
   2*å π*(18+3*Y/X)*(1+1/(2*u-2))^4+2:=by
 have xd:0<Y:=by linarith
 have hX0:(0:ℝ)<X:=by exact_mod_cast hX
 set w:ℝ → ℝ:=λ t ↦ Ù (-(1/Y^2)*t^2) with H
 have O:Þ w:=Ῑ (by positivity)
 set D:ℕ → ℝ:=λ n ↦ (n.divisors.card:ℝ)*(n:ℝ)^(-u) with hD
 have hD0:∀ n,0 ≤ D n:=λ n ↦ by simp only[hD]; positivity
 have G:ä D:=by
  refine summable_of_sum_range_le hD0 (c:=(1+1/(u-1))^2) (λ Z ↦ ?_)
  have h:=an9 hu Z
  calc ∑ n∈Ó Z,D n ≤ ∑ n∈Icc 1 Z,D n:=by
        rw[sw]
        have:∑ n∈Ico 0 Z,D n=D 0+∑ n∈Ico 1 Z,D n:=by
         rcases ό Z with L | Q
         ·subst L; simp[hD]
         ·rw[pd Q]
        rw[this]
        have a4t:D 0=0:=by simp[hD]
        rw[a4t,ϟ]
        exact Ŷ (λ n E ↦ by
         simp only[Ἳ,ē] at E ⊢; omega) (λ n _ _ ↦ hD0 n)
   _=_:=rfl
   _ ≤ _:=h
 set a:ℕ → ℝ → ℂ:=λ n t ↦ (Ź X n:ℂ)/(n:ℂ)^((u:ℂ)+t *I) with ha
 have wm:∀ t:ℝ,1<((u:ℂ)+t *I).re:=λ t ↦ by simp; exact hu
 have zv:∀ t:ℝ,ć X ((u:ℂ)+t *I)=∑' n,a n t:=λ t ↦ 𝓷 (wm t) X
 have B:∀ n t,‖a n t‖ ≤ D n:=by
  intro n t
  rcases ό n with L | Q
  ·subst L
   have:((u:ℂ)+t *I)≠0:=λ h ↦ by have:=ĸ Ἲ h; simp at this; linarith
   simp[ha,o7 this,hD]
  ·simp only[ha,hD]
   rw[ź,ó Q,Ĺ,Ě]
   have hc:=ᾓ hX Q
   have tu:((u:ℂ)+t *I).re=u:=by simp
   rw[tu,Ἶ (by positivity), ←  ᾃ]
   gcongr
 have a4u:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)‖ ≤ ∑' n,D n:=by
  intro t
  rw[zv]
  exact (ᾡ (ὖ (λ _ ↦ ċ _)
   (λ n ↦ B n t) G)).trans (𝕱 (λ n ↦ B n t)
    (ὖ (λ _ ↦ ċ _) (λ n ↦ B n t) G) G)
 have wv:â (λ t:ℝ ↦ ć X ((u:ℂ)+t *I)):=by
  apply ma.mpr
  intro t
  have te:(u:ℂ)+t *I≠1:=λ h ↦ by
   have:=ĸ Ἲ h; simp at this; linarith
  have hc:â (λ t:ℝ ↦ (u:ℂ)+t *I):=by fun_prop
  exact (𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).continuousAt
   (ᾁ.mem_nhds te) |>.comp (f:=λ t:ℝ ↦ (u:ℂ)+t *I) hc.continuousAt
 have J:Þ (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2*w t):=by
  refine Integrable.mono' (O.const_mul ((∑' n,D n)^2)) ?_
   (Û (λ t ↦ ?_))
  ·exact ((wv.norm.pow 2).mul (by simp only[H]; fun_prop)).aestronglyMeasurable
  ·rw[Ě,ġ (by simp only[H]; positivity)]
   exact ą (Ĉ (ċ _) (a4u t) 2)
    (by simp only[H]; positivity)
 refine ⟨J, ?_⟩
 set ε:ℝ:=1/(2*Y) with hε
 have a4v:0<ε:=by positivity
 obtain ⟨Z,hZ⟩:∃ Z:ℕ,∑' k,D (k+Z) ≤ ε:=by
  have:=(tendsto_sum_nat_add D).eventually (Iic_mem_nhds a4v)
  obtain ⟨Z,hZ⟩:=this.exists
  exact ⟨Z,hZ⟩
 set P:ℝ → ℂ:=λ t ↦ ∑ n∈Ico 1 Z,((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)*ű t n with hP
 have hPa:∀ t:ℝ,P t=∑ n∈Ó Z,a n t:=by
  intro t
  rw[sw]
  rcases ό Z with L | Q
  ·subst L; simp[hP]
  rw[pd Q]
  have L:a 0 t=0:=by
   have:((u:ℂ)+t *I)≠0:=λ h ↦ by have:=ĸ Ἲ h; simp at this; linarith
   simp[ha,o7 this]
  rw[L,ϟ]
  refine û rfl (λ n E ↦ ?_)
  rw[Ἳ] at E
  simp only[ha]
  rw[ᾮ,aqh E.1]
  push_cast; ring
 have yc:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)-P t‖ ≤ ε:=by
  intro t
  have hsa:ä (λ n ↦ a n t):=
   (ὖ (λ _ ↦ ċ _) (λ n ↦ B n t) G).of_norm
  have e:=hsa.sum_add_tsum_nat_add Z
  rw[zv,hPa, ←  e,𝕾]
  have hsn:ä (λ k ↦ ‖a (k+Z) t‖):=
   ὖ (λ _ ↦ ċ _) (λ k ↦ B (k+Z) t)
    ((ά Z).mpr G)
  exact (ᾡ hsn).trans ((hsn.tsum_le_tsum (λ k ↦ B (k+Z) t)
   ((ά Z).mpr G)).trans hZ)
 have hmv:=𝓨 (Ico 1 Z) (λ n E ↦ (Ἳ.mp E).1)
  (λ n ↦ ((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)) hY
 have a0t:∑ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖^2*(3*Y+18*n) ≤ 
   (18+3*Y/X)*(1+1/(2*u-2))^4:=by
  have hb:∀ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖^2*(3*Y+18*n) ≤ 
    (18+3*Y/X)*((n.divisors.card:ℝ)^2*(n:ℝ)^(-(2*u-1))):=by
   intro n E
   rw[Ἳ] at E
   have t6:(0:ℝ)<n:=by exact_mod_cast E.1
   rw[Ĺ,Ě,é,ŝ]
   by_cases K:n ≤ X
   ·rw[ᾔ E.1 K]; simp; positivity
   push Not at K
   have hc:=ᾓ hX E.1
   have hc2:Ź X n^2 ≤ (n.divisors.card:ℝ)^2:=by
    rw[ ←  é]; exact Ĉ (Ŕ _) hc 2
   have V:((n:ℝ)^(-u))^2=(n:ℝ)^(-(2*u-1))*(n:ℝ)⁻¹:=by
    rw[ ←  ϊ, ←  Ε t6.le, ←  o2, ←  œ t6]
    congr 1; push_cast; ring
   have a4w:(X:ℝ)<n:=by exact_mod_cast K
   have hinv:(n:ℝ)⁻¹*(3*Y+18*n) ≤ 18+3*Y/X:=by
    have e:(n:ℝ)⁻¹*(3*Y+18*n)=3*Y/n+18:=by field_simp
    rw[e]
    have:3*Y/n ≤ 3*Y/X:=Ş (by positivity) hX0 a4w.le
    linarith
   have zc:0 ≤ (n:ℝ)^(-(2*u-1)):=by positivity
   calc Ź X n^2*((n:ℝ)^(-u))^2*(3*Y+18*n)
     = Ź X n^2*(n:ℝ)^(-(2*u-1))*((n:ℝ)⁻¹*(3*Y+18*n)):=by
         rw[V]; ring
    _ ≤ (n.divisors.card:ℝ)^2*(n:ℝ)^(-(2*u-1))*(18+3*Y/X):=by
        gcongr
    _=_:=by ring
  refine (đ hb).trans ?_
  rw[ ←  Ħ]
  gcongr
  have h:=ai1 (σ:=2*u-1) (by linarith) Z
  rw[show 2*u-1-1=2*u-2 by ring] at h
  refine ī ?_ h
  exact Ŷ (λ n E ↦ by
   simp only[Ἳ,ē] at E ⊢; omega) (λ n _ _ ↦ by positivity)
 have a4x:∀ t:ℝ,‖P t‖ ≤ ∑ n∈Ico 1 Z,‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖:=by
  intro t
  refine (ŀ _ _).trans (đ (λ n _ ↦ ?_))
  rw[ĉ]
  have:‖ű t n‖=1:=by
   unfold ű; rw[ ←  ofReal_neg]; exact k9 _
  rw[this,ĝ]
 have ax1:â P:=by simp only[hP,ű]; fun_prop
 have a0u:Þ (λ t ↦ ‖P t‖^2*w t):=by
  refine Integrable.mono' (O.const_mul ((∑ n∈Ico 1 Z,
   ‖((Ź X n*(n:ℝ)^(-u):ℝ):ℂ)‖)^2)) ?_ (Û (λ t ↦ ?_))
  ·exact ((ax1.norm.pow 2).mul (by simp only[H]; fun_prop)).aestronglyMeasurable
  ·rw[Ě,ġ (by simp only[H]; positivity)]
   exact ą (Ĉ (ċ _) (a4x t) 2)
    (by simp only[H]; positivity)
 have wu:∀ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t ≤ 2*(‖P t‖^2*w t)+2*ε^2*w t:=by
  intro t
  have h1:‖ć X ((u:ℂ)+t *I)‖ ≤ ‖P t‖+ε:=by
   have:=norm_le_insert' (ć X ((u:ℂ)+t *I)) (P t)
   linarith[yc t]
  have hw0:0 ≤ w t:=by simp only[H]; positivity
  have h2:‖ć X ((u:ℂ)+t *I)‖^2 ≤ 2*‖P t‖^2+2*ε^2:=by
   nlinarith[ċ (ć X ((u:ℂ)+t *I)),ċ (P t),ĩ (‖P t‖-ε)]
  nlinarith
 have hI1:Þ (λ t:ℝ ↦ 2*(‖P t‖^2*w t)):=a0u.const_mul 2
 have W:Þ (λ t:ℝ ↦ 2*ε^2*w t):=O.const_mul (2*ε^2)
 have hI:∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t ≤ 
   ∫ t:ℝ,(2*(‖P t‖^2*w t)+2*ε^2*w t):=integral_mono J (hI1.add W) wu
 rw[integral_add hI1 W,ù,ù] at hI
 have hw2:∫ t:ℝ,w t ≤ 2*Y:=by
  have:=z0 xd 1 ì
  simpa [H] using this
 have bef:2*ε^2*(2*Y) ≤ 1:=by
  rw[hε]; field_simp; nlinarith
 calc ∫ t:ℝ,‖ć X ((u:ℂ)+t *I)‖^2*w t
        ≤  (2*∫ t:ℝ,‖P t‖^2*w t)+2*ε^2*(∫ t:ℝ,w t):=hI
  _ ≤ 2*(å π*((18+3*Y/X)*(1+1/(2*u-2))^4))+2*ε^2*(2*Y):=by
      gcongr
      exact hmv.trans (î a0t (ϒ _))
  _ ≤ _:=by
      have:0 ≤ å π*((18+3*Y/X)*(1+1/(2*u-2))^4):=by positivity
      nlinarith
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma y3 {T:ℝ} (j:1<T):T^(1/Ñ T)=Ù 1:=by
 have k:0<T:=by linarith
 rw[ἂ k]
 congr 1
 have:Ñ T≠0:=(ϑ j).ne'
 field_simp
lemma ah4 {T M k D u:ℝ} (X:Ù 1 ≤ T) (hM:1 ≤ M)
  (N:0 ≤ k) (S:0 ≤ D)
  (h1:k ≤ M*T^((133:ℝ)/100)*Ñ T^4) (h2:D ≤ M*Ñ T^4)
  (x8:1/2 ≤ u) (V:u ≤ 1+1/Ñ T):
  k^((1+1/Ñ T-u)/(1+1/Ñ T-1/2))*
   D^((u-1/2)/(1+1/Ñ T-1/2)) ≤ 
   Ù 3*M*Ñ T^4*T^((133:ℝ)/50*(1-u)):=by
 set L:=Ñ T with Z
 have E:1<T:=ἰ (by have:=ϓ 1; linarith) X
 have U:0<T:=by linarith
 have hL1:1 ≤ L:=by rw[Z, ←  ᾀ 1]; exact ĥ (ĳ 1) X
 set b:=1+1/L with H
 have hbh : 1 / 2 ≤ b - 1 / 2 := by rw[H]; have:0<1/L:=by positivity
                                    linarith
 set θ1:=(b-u)/(b-1/2) with Y
 set θ2:=(u-1/2)/(b-1/2) with W
 have K:0<b-1/2:=by linarith
 have O:0 ≤ θ1:=Ū (by linarith) K.le
 have P:0 ≤ θ2:=Ū (by linarith) K.le
 have q:θ1+θ2=1:=by
  rw[Y,W, ←  add_div,show b-u+(u-1/2)=b-1/2 by ring,div_self K.ne']
 have G:0<M*L^4:=by positivity
 have hA:k^θ1 ≤ (M*L^4)^θ1*(T^((133:ℝ)/100))^θ1:=by
  rw[ ←  Ϝ G.le (by positivity)]
  exact ϲ N (by linarith[show M*T^((133:ℝ)/100)*L^4=
   M*L^4*T^((133:ℝ)/100) by ring]) O
 have hB:D^θ2 ≤ (M*L^4)^θ2:=ϲ S h2 P
 have Q:θ1 ≤ 2*(1-u)+2/L:=by
  rw[Y,ĕ K]
  have h0:0 ≤ 1-u+1/L:=by rw[H] at V; linarith
  have hp:0 ≤ (1-u+1/L)*(2/L):=Ģ h0 (by positivity)
  have e:(2*(1-u)+2/L)*(b-1/2)=(1-u+1/L)+(1-u+1/L)*(2/L):=by
   rw[H]; ring
  rw[e]
  have e2:b-u=1-u+1/L:=by rw[H]; ring
  rw[e2]; linarith
 have as8:(T^((133:ℝ)/100))^θ1 ≤ Ù 3*T^((133:ℝ)/50*(1-u)):=by
  rw[ ←  Ε U.le]
  calc T^((133:ℝ)/100*θ1) ≤ T^((133:ℝ)/50*(1-u)+(133/50)*(1/L)):=by
        apply ĺ E.le
        have:=î Q (by norm_num:(0:ℝ) ≤ 133/100)
        have e:(133:ℝ)/100*(2*(1-u)+2/L)=133/50*(1-u)+133/50*(1/L):=by
         ring
        linarith
   _ = T^((133:ℝ)/50*(1-u))*(T^(1/L))^((133:ℝ)/50):=by
       rw[œ U, ←  Ε U.le]; ring_nf
   _ = T^((133:ℝ)/50*(1-u))*Ù ((133:ℝ)/50):=by
       rw[Z,y3 E, ←  Real.exp_mul]; ring_nf
   _ ≤ T^((133:ℝ)/50*(1-u))*Ù 3:=by
       gcongr; norm_num
   _=_:=by ring
 calc k^θ1*D^θ2 ≤ ((M*L^4)^θ1*(T^((133:ℝ)/100))^θ1)*(M*L^4)^θ2:=
       Ď hA hB (by positivity) (by positivity)
  _ = (M*L^4)^(θ1+θ2)*(T^((133:ℝ)/100))^θ1:=by
      rw[œ G]; ring
  _=M*L^4*(T^((133:ℝ)/100))^θ1:=by rw[q,Ϸ]
  _ ≤ M*L^4*(Ù 3*T^((133:ℝ)/50*(1-u))):=by gcongr
  _=_:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma 𝖗 (X:ℕ) {Y:ℝ} (q:1 ≤ Y) {σ:ℝ} (E:1/4 ≤ σ) (D:σ ≤ 2):
  Þ (λ t:ℝ ↦ ‖Ĭ X Y ((σ:ℂ)+t *I)‖^2):=by
 obtain ⟨K,F,z⟩:=y2 X q
 have B:0<Y:=by linarith
 refine Integrable.mono' ((Ῑ (b:=1/Y^2) (by positivity)).const_mul K)
  ?_ (Û (λ t ↦ ?_))
 ·apply kk
  apply Continuous.pow
  apply Continuous.norm
  have hc:â (λ t:ℝ ↦ (σ:ℂ)+t *I):=by fun_prop
  exact ma.mpr (λ t ↦ (𝖑 X Y (by simp; linarith)).continuousAt.comp
   (f:=λ t:ℝ ↦ (σ:ℂ)+t *I) hc.continuousAt)
 ·rw[Ě,ġ (by positivity)]
  have:=z ((σ:ℂ)+t *I) (by simp; linarith) (by simp; linarith)
  have j:((σ:ℂ)+t *I).im=t:=by simp
  rw[j] at this
  calc _ ≤ K*Ù (-(t^2/Y^2)):=this
   _=_:=by congr 2; ring
lemma aoi (X:ℕ) {Y:ℝ} (j:1 ≤ Y):∃ M:ℝ,∀ s:ℂ,1/4 ≤ s.re → s.re ≤ 2 → 
  ‖Ĭ X Y s‖ ≤ M:=by
 obtain ⟨K,u,g⟩:=y2 X j
 refine ⟨å K,λ s q k ↦ ?_⟩
 have h:=g s q k
 have d:Ù (-(s.im^2/Y^2)) ≤ 1:=by
  rw[ῤ]; have:0 ≤ s.im^2/Y^2:=by positivity
  linarith
 have:‖Ĭ X Y s‖^2 ≤ K:=h.trans (by nlinarith)
 exact 𝕵 this
lemma alr {X:ℕ} (C:1 ≤ X) {Y:ℝ} (L:6 ≤ Y) {b:ℝ} (q:1<b) (B:b ≤ 2):
  ģ (Ĭ X Y) b ≤ 2*(2*å π*(18+3*Y/X)*(1+1/(2*b-2))^4+2):=by
 have M:0<Y:=by linarith
 obtain ⟨j,F⟩:=𝓞 C L q
 have D:∀ t:ℝ,‖Ĭ X Y ((b:ℂ)+t *I)‖^2 ≤ 
   2*(‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
  intro t
  set s:ℂ:=(b:ℂ)+t *I with k
  have A:s.re=b:=by simp[k]
  have z:s.im=t:=by simp[k]
  have J:s≠1:=by intro h; have:=ĸ Ἲ h; rw[A] at this; simp at this; linarith
  rw[ᾉ J,ĉ,ĉ,𝖚,A,z,ź]
  have G:0<‖s+1‖:=Ἧ.mpr (λ h ↦ by
   have:=ĸ Ἲ h; simp[k] at this; linarith)
  have H:‖s-1‖/‖s+1‖ ≤ 1:=by
   rw[ō G]; exact 𝖘 (by rw[A]; linarith)
  have N:Ù ((b^2-t^2)/Y^2)^2 ≤ 2*Ù (-(1/Y^2)*t^2):=by
   rw[ ←  Ο]
   have e:((2:ℕ):ℝ)*((b^2-t^2)/Y^2)=
     2*b^2/Y^2+(-(1/Y^2)*t^2+-(t^2/Y^2)):=by
    push_cast; field_simp; ring
   rw[e,Į,Į]
   have O:Ù (2*b^2/Y^2) ≤ 2:=by
    have K:=ὠ
    have:2*b^2/Y^2 ≤ Ñ 2:=by
     have:2*b^2/Y^2 ≤ 8/36:=by
      rw[ħ (by positivity) (by norm_num)]; nlinarith
     linarith
    calc _ ≤ Ù (Ñ 2):=Ŏ.mpr this
     _=2:=ϛ (by norm_num)
   have Q:Ù (-(t^2/Y^2)) ≤ 1:=by
    rw[ῤ]; have:0 ≤ t^2/Y^2:=by positivity
    linarith
   have P:=ĳ (-(1/Y^2)*t^2)
   calc Ù (2*b^2/Y^2)*(Ù (-(1/Y^2)*t^2)*Ù (-(t^2/Y^2)))
      ≤  2*(Ù (-(1/Y^2)*t^2)*1):=by gcongr
    _=_:=by ring
  calc (‖s-1‖/‖s+1‖*‖ć X s‖*Ù ((b^2-t^2)/Y^2))^2
     ≤  (1*‖ć X s‖*Ù ((b^2-t^2)/Y^2))^2:=by gcongr
   _=‖ć X s‖^2*Ù ((b^2-t^2)/Y^2)^2:=by ring
   _ ≤ ‖ć X s‖^2*(2*Ù (-(1/Y^2)*t^2)):=by gcongr
   _=_:=by ring
 unfold ģ
 calc ∫ t:ℝ,‖Ĭ X Y ((b:ℂ)+t *I)‖^2
    ≤  ∫ t:ℝ,2*(‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=
       integral_mono (𝖗 X (by linarith) (by linarith) B) (j.const_mul 2) D
  _ = 2*∫ t:ℝ,‖ć X ((b:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2):=
      ù _ _
  _ ≤ _:=by gcongr
lemma arz {X:ℕ} {Y:ℝ} (Q:0<Y) {s:ℂ} (N:0 ≤ s.re) (_:s.re ≤ 6)
  (k:6 ≤ |s.im|) (D:|s.im| ≤ Y):‖ć X s‖^2 ≤ 15*‖Ĭ X Y s‖^2:=by
 have L:s≠1:=by intro h; rw[h] at k; simp at k; linarith
 rw[ᾉ L,ĉ,ĉ,𝖚,ź]
 have J:6 ≤ ‖s-1‖:=by
  have:=ň (s-1); simp at this; linarith
 have A:0<‖s+1‖:=ἰ (by linarith) ((𝖘 N).trans' J)
 have B:3/4 ≤ ‖s-1‖/‖s+1‖:=by
  rw[Ĥ A]
  have:‖s+1‖ ≤ ‖s-1‖+2:=by
   calc ‖s+1‖=‖(s-1)+2‖:=by ring_nf
    _ ≤ ‖s-1‖+‖(2:ℂ)‖:=Ś _ _
    _=‖s-1‖+2:=by norm_num
  linarith
 have H:Ù (-1) ≤ Ù ((s.re^2-s.im^2)/Y^2):=by
  apply Ŏ.mpr
  have:s.im^2 ≤ Y^2:=by rw[ ←  é]; exact Ĉ (Ŕ _) D 2
  rw[Ĥ (by positivity)]; nlinarith[ĩ s.re]
 have V:Ù (-1)*Ù 1=1:=by rw[ ←  Į]; simp
 have G:Ù 1<2.7182818286:=ὣ
 have O:0<Ù (-1):=ĳ _
 set q:=‖s-1‖/‖s+1‖*Ù ((s.re^2-s.im^2)/Y^2)
 have P:3/4*Ù (-1) ≤ q:=Ď B H O.le (by positivity)
 have K:1 ≤ 15*q^2:=by
  have U:(3/4*Ù (-1))^2 ≤ q^2:=Ĉ (by positivity) P 2
  have S:1 ≤ 15*(3/4*Ù (-1))^2:=by
   have:Ù (-1)=1/Ù 1:=by rw[ὸ,ώ]
   rw[this]
   rw[show 15*(3/4*(1/Ù 1))^2=135/16/Ù 1^2 by field_simp; ring]
   rw[Ĥ (by positivity)]
   nlinarith[ĳ 1]
  linarith
 calc ‖ć X s‖^2 ≤ 15*q^2*‖ć X s‖^2:=by nlinarith[ĩ ‖ć X s‖]
  _=_:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma Ὧ {T:ℝ} (d:Ù 8 ≤ T):2980 ≤ T∧8 ≤ Ñ T:=by
 have j:(2980:ℝ) ≤ Ù 8:=by
  have:=ϓ 1
  have e:Ù 8=Ù 1^8:=by rw[ ←  Ο]; norm_num
  have k:(2.7182818283:ℝ)<Ù 1:=ᾢ
  rw[e]
  calc (2980:ℝ) ≤ 2.7182818283^8:=by norm_num
   _ ≤ Ù 1^8:=by gcongr
 refine ⟨j.trans d, ?_⟩
 rw[ ←  ᾀ 8]
 exact ĥ (ĳ 8) d
lemma aoj {T:ℝ} (E:Ù 8 ≤ T):
  (2*(T+10))^((33:ℝ)/100)*(3*(T+10)*(1+Ñ (⌈T⌉₊:ℕ))+18*(⌈T⌉₊:ℕ))
   + (T+10) ≤ 110*T^((133:ℝ)/100)*Ñ T^4:=by
 obtain ⟨B,F⟩:=Ὧ E
 set L:=Ñ T
 have x:0<T:=by linarith
 have M:(T:ℝ) ≤ (⌈T⌉₊:ℕ):=Ϡ T
 have C:((⌈T⌉₊:ℕ):ℝ)<T+1:=ἳ x.le
 have k:(0:ℝ)<(⌈T⌉₊:ℕ):=by linarith
 have G:Ñ (⌈T⌉₊:ℕ) ≤ 2*L:=by
  have A:Ñ (⌈T⌉₊:ℕ) ≤ Ñ (T^2):=ĥ k (by nlinarith)
  rw[ń] at A; push_cast at A; linarith
 have H:2*(T+10) ≤ 4*T:=by linarith
 have D:(2*(T+10))^((33:ℝ)/100) ≤ 2*T^((33:ℝ)/100):=by
  calc (2*(T+10))^((33:ℝ)/100) ≤ (4*T)^((33:ℝ)/100):=
        ϲ (by positivity) H (by norm_num)
   _=(4:ℝ)^((33:ℝ)/100)*T^((33:ℝ)/100):=Ϝ (by norm_num) x.le
   _ ≤ 2*T^((33:ℝ)/100):=by
       gcongr
       calc (4:ℝ)^((33:ℝ)/100) ≤ (4:ℝ)^((1:ℝ)/2):=
             ĺ (by norm_num) (by norm_num)
        _ = 2:=by
            rw[show (4:ℝ)=2^(2:ℝ) by norm_num, ←  Ε (by norm_num)]; norm_num
 have J:3*(T+10)*(1+Ñ (⌈T⌉₊:ℕ))+18*(⌈T⌉₊:ℕ) ≤ 54*T*L:=by
  have N:0 ≤ Ñ (⌈T⌉₊:ℕ):=rh _
  nlinarith
 have q:T^((33:ℝ)/100)*T=T^((133:ℝ)/100):=by
  rw[ ←  Real.rpow_add_one x.ne']; norm_num
 have f:T ≤ T^((133:ℝ)/100):=by
  calc T=T^(1:ℝ):=(Ϸ T).symm
   _ ≤ _:=ĺ (by linarith) (by norm_num)
 have K:L ≤ L^4:=by
  have Q:1 ≤ L^3:=Β (by linarith)
  nlinarith
 have O:0 ≤ T^((33:ℝ)/100):=by positivity
 calc _ ≤ 2*T^((33:ℝ)/100)*(54*T*L)+2*T:=
       Ŝ (Ď D J (by positivity) (by positivity)) (by linarith)
  _=108*(T^((33:ℝ)/100)*T)*L+2*T:=by ring
  _ ≤ 108*T^((133:ℝ)/100)*L+2*T^((133:ℝ)/100)*L:=by
      rw[q]; nlinarith[f,show (1:ℝ) ≤ L by linarith]
  _=110*T^((133:ℝ)/100)*L:=by ring
  _ ≤ _:=by gcongr
lemma aok {L Y X:ℝ} (F:8 ≤ L) (C:0<X) (f:3*Y/X ≤ 6) (E:0 ≤ Y):
  2*(2*å π*(18+3*Y/X)*(1+L/2)^4+2) ≤ 197*L^4:=by
 have d:(1+L/2)^4 ≤ L^4:=Ĉ (by positivity) (by linarith) 4
 have j:å π ≤ 2:=by
  rw[show (2:ℝ)=å 4 by rw[show (4:ℝ)=2^2 by norm_num,ϰ (by norm_num)]]
  exact ϝ (by linarith[ᾜ])
 have z:1 ≤ L^4:=Β (by linarith)
 have D:0 ≤ 3*Y/X:=by positivity
 have B:2*å π*(18+3*Y/X) ≤ 2*2*24:=
  Ď (by linarith) (by linarith) (by positivity) (by norm_num)
 have g:2*å π*(18+3*Y/X)*(1+L/2)^4 ≤ (2*2*24)*L^4:=
  Ď B d (by positivity) (by norm_num)
 linarith
set_option maxHeartbeats 2000000 in
lemma akp (criticalBound : Fleet687.Analysis.CriticalGrowth) :∃ C0:ℝ,0<C0∧∀ T:ℝ,Ù 8 ≤ T → ∀ u B P:ℝ,
  1/2 ≤ u → u ≤ 6 → B ≤ P → (6 ≤ B∨P ≤ -6) → -(T+4) ≤ B → P ≤ T+4 → 
  ∫ t in B..P,‖ć ⌈T⌉₊ ((u:ℂ)+t *I)‖^2 ≤ 
   C0*Ñ T^4*max 1 (T^((133:ℝ)/50*(1-u))):=by
 obtain ⟨K1,a40,hK1⟩:=ah3 criticalBound
 set M:ℝ:=110*K1+197 with hM
 have w6:1 ≤ M:=by rw[hM]; linarith
 have a0y:197 ≤ M:=by rw[hM]; linarith
 refine ⟨15*Ù 3*M+300,by positivity, ?_⟩
 intro T hT u B P x8 hu2 G y8 ht1 ht2
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 set X:ℕ:=⌈T⌉₊ with atu
 set Y:ℝ:=T+10 with N
 have ua:0<T:=by linarith
 have hX1:(T:ℝ) ≤ X:=Ϡ T
 have hX:1 ≤ X:=by
  have:(1:ℝ) ≤ X:=by linarith
  exact_mod_cast this
 have hY6:6 ≤ Y:=by rw[N]; linarith
 have xd:0<Y:=by linarith
 have ug:0<L:=by linarith
 have a0z:1 ≤ max 1 (T^((133:ℝ)/50*(1-u))):=ğ _ _
 have hL4:0 ≤ L^4:=by positivity
 have V:∀ t∈ἇ B P,6 ≤ |t|∧|t| ≤ T+4:=by
  intro t D
  rw[Ἷ G] at D
  rcases y8 with h | h
  ·rw[Ċ (by linarith[D.1])]; constructor <;> linarith[D.1,D.2]
  ·rw[Ϟ (by linarith[D.2])]; constructor <;> linarith[D.1,D.2]
 have wv:è (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2) (ἇ B P):=by
  have hc:â (λ t:ℝ ↦ (u:ℂ)+t *I):=by fun_prop
  have wd:𝔦 (λ t:ℝ ↦ (u:ℂ)+t *I) (ἇ B P) ({1}ᶜ:Set ℂ):=by
   intro t D h
   simp only[rq] at h
   have:=ĸ Complex.im h; simp at this
   have:=(V t D).1; rw[‹t=0›] at this; simp at this; linarith
  exact (((𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hc.continuousOn wd).norm).pow 2
 have atv:ø (λ t:ℝ ↦ ‖ć X ((u:ℂ)+t *I)‖^2) Ė B P:=
  wv.intervalIntegrable
 rcases ų (1+1/L) u with Z | Z
 ·
  obtain ⟨Q,hbd⟩:=𝓞 hX hY6 (show 1<u by
   have:0<1/L:=by positivity
   linarith)
  have wu:∀ t∈ἇ B P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
   intro t D
   have h:=V t D
   have hw:Ù (-1) ≤ Ù (-(1/Y^2)*t^2):=by
    apply Ŏ.mpr
    have:t^2 ≤ Y^2:=by
     rw[ ←  é]; exact Ĉ (Ŕ _) (by rw[N]; linarith[h.2]) 2
    have:1/Y^2*t^2 ≤ 1:=by
     rw[ῇ,Œ,ō (by positivity)]; exact this
    linarith
   have he:1 ≤ 3*Ù (-1):=by
    rw[ὸ]
    have:=ὣ
    rw[ ←  ᾃ,Ĥ (ĳ 1)]; linarith
   nlinarith[ĩ ‖ć X ((u:ℂ)+t *I)‖]
  have h1:∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    ∫ t in B..P,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=
   ᾼ G atv ((Q.const_mul 3).intervalIntegrable)
    (λ t D ↦ wu t (by rw[Ἷ G]; exact D))
  have h2:∫ t in B..P,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)) ≤ 
    ∫ t:ℝ,3*(‖ć X ((u:ℂ)+t *I)‖^2*Ù (-(1/Y^2)*t^2)):=by
   rw[ᾟ G]
   exact setIntegral_le_integral (Q.const_mul 3) (Û (λ t ↦ by positivity))
  rw[ù] at h2
  have hq:1/(2*u-2) ≤ L/2:=by
   have:2/L ≤ 2*u-2:=by
    have:1/L ≤ u-1:=by linarith
    rw[ĕ ug] at this ⊢; nlinarith
   have h2L:0<2/L:=by positivity
   rw[ĕ (by linarith)]
   calc (1:ℝ)=L/2*(2/L):=by field_simp
    _ ≤ L/2*(2*u-2):=by gcongr
  have beg  : 0 < 2 * u - 2 := by have:0<1/L:=by positivity
                                  linarith
  have hq4:(1+1/(2*u-2))^4 ≤ L^4:=by
   apply Ĉ (by positivity); linarith
  have hYX:3*Y/X ≤ 6:=by
   rw[ĕ (by linarith)]; rw[N]; linarith
  have hpi:å π ≤ 2:=by
   rw[show (2:ℝ)=å 4 by rw[show (4:ℝ)=2^2 by norm_num,ϰ (by norm_num)]]
   exact ϝ (by linarith[ᾜ])
  have beh:2*å π*(18+3*Y/X)*(1+1/(2*u-2))^4+2 ≤ 98*L^4:=by
   have h1L:1 ≤ L^4:=Β (by linarith)
   have:2*å π*(18+3*Y/X) ≤ 2*2*24:=by
    have:0 ≤ å π:=ϒ _
    have:0 ≤ 3*Y/X:=by positivity
    nlinarith
   nlinarith[ϒ π,show 0 ≤ 3*Y/X by positivity,
    show 0 ≤ (1+1/(2*u-2))^4 by positivity]
  calc ∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 3*(98*L^4):=by linarith
   _ ≤ 300*L^4*1:=by nlinarith
   _ ≤ (15*Ù 3*M+300)*L^4*max 1 (T^((133:ℝ)/50*(1-u))):=by
       have:0 ≤ 15*Ù 3*M:=by positivity
       nlinarith[î a0z hL4]
 ·
  set b:=1+1/L with hb
  have h1L:0<1/L:=by positivity
  have hb1:1<b:=by rw[hb]; linarith
  have hb2:b ≤ 9/8:=by
   rw[hb]; have:1/L ≤ 1/8:=by rw[ħ ug (by norm_num)]; linarith
   linarith
  obtain ⟨MF,hMF⟩:=aoi X (by linarith:(1:ℝ) ≤ Y)
  have h3l:=ahw (Ĭ X Y) (a:=1/2) (b:=b) (δ:=1/8) (M:=MF)
   (by linarith) (by norm_num)
   (by
    intro s hs
    exact (𝖑 X Y (by linarith[hs.1])).differentiableWithinAt)
   (λ s h1 h2 ↦ hMF s (by linarith) (by linarith))
   (by simpa using 𝖗 X (by linarith:(1:ℝ) ≤ Y) (σ:=1/2) (by norm_num) (by norm_num))
   (𝖗 X (by linarith:(1:ℝ) ≤ Y) (by linarith) (by linarith))
   x8 Z.le (T+4)
  have hJ1:ģ (Ĭ X Y) (1/2) ≤ M*T^((133:ℝ)/100)*L^4:=by
   refine (hK1 X Y hX hY6).trans ?_
   have h:=aoj hT
   rw[ ←  atu] at h
   have:K1*((2*Y)^((33:ℝ)/100)*(3*Y*(1+Ñ X)+18*X)+Y) ≤ 
     K1*(110*T^((133:ℝ)/100)*L^4):=î h a40
   have tj:0 ≤ T^((133:ℝ)/100)*L^4:=by positivity
   calc _ ≤ K1*(110*T^((133:ℝ)/100)*L^4):=this
    _=(110*K1)*(T^((133:ℝ)/100)*L^4):=by ring
    _ ≤ M*(T^((133:ℝ)/100)*L^4):=by
        apply ą _ tj; rw[hM]; linarith
    _=_:=by ring
  have hJ2:ģ (Ĭ X Y) b ≤ M*L^4:=by
   refine (alr hX hY6 hb1 (by linarith)).trans ?_
   have e:1/(2*b-2)=L/2:=by rw[hb]; field_simp; ring
   rw[e]
   have hYX:3*Y/X ≤ 6:=by
    rw[ĕ (by linarith)]; rw[N]; linarith
   refine (aok hL8 (by linarith) hYX xd.le).trans ?_
   exact ą a0y hL4
  have a41:0 ≤ ģ (Ĭ X Y) (1/2):=ă (λ _ ↦ ĩ _)
  have a42:0 ≤ ģ (Ĭ X Y) b:=ă (λ _ ↦ ĩ _)
  have hia:=ah4 (ī (Ŏ.mpr (by norm_num)) hT) w6 a41 a42 hJ1 hJ2 x8 Z.le
  have wu:∀ t∈ἇ B P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=by
   intro t D
   have h:=V t D
   exact arz xd (by simp; linarith) (by simp; linarith) (by simpa using h.1)
    (by simp; rw[N]; linarith[h.2])
  have atw:Þ (λ t:ℝ ↦ ‖Ĭ X Y ((u:ℂ)+t *I)‖^2):=
   𝖗 X (by linarith) (by linarith) (by linarith)
  have h1:∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2 ≤ 
    ∫ t in B..P,15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=
   ᾼ G atv ((atw.const_mul 15).intervalIntegrable)
    (λ t D ↦ wu t (by rw[Ἷ G]; exact D))
  have h2:∫ t in B..P,15*‖Ĭ X Y ((u:ℂ)+t *I)‖^2 ≤ 
    15*∫ t in ż (-(T+4)) (T+4),‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=by
   rw[ὥ,ᾟ G]
   refine î ?_ (by norm_num)
   exact setIntegral_mono_set atw.integrableOn
    (Û (λ t ↦ ĩ _))
    (𝖟.trans (Set.Icc_subset_Icc ht1 ht2)).eventuallyLE
  have a00:T^((133:ℝ)/50*(1-u)) ≤ max 1 (T^((133:ℝ)/50*(1-u))):=
   ļ _ _
  calc ∫ t in B..P,‖ć X ((u:ℂ)+t *I)‖^2
     ≤  15*∫ t in ż (-(T+4)) (T+4),‖Ĭ X Y ((u:ℂ)+t *I)‖^2:=h1.trans h2
   _ ≤ 15*(ģ (Ĭ X Y) (1/2)^((b-u)/(b-1/2))*
        ģ (Ĭ X Y) b^((u-1/2)/(b-1/2))):=by gcongr
   _ ≤ 15*(Ù 3*M*L^4*T^((133:ℝ)/50*(1-u))):=by gcongr
   _ ≤ (15*Ù 3*M+300)*L^4*max 1 (T^((133:ℝ)/50*(1-u))):=by
       have tj:0 ≤ Ù 3*M*L^4:=by positivity
       have:0 ≤ (300:ℝ)*L^4*max 1 (T^((133:ℝ)/50*(1-u))):=by positivity
       nlinarith[î a00 tj]
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma akr (tn R θ:ℝ):
  ü (3+tn*I) R θ=((3+R*Ő θ:ℝ):ℂ)+((tn+R*ľ θ:ℝ):ℂ)*I:=by
 apply Ὥ
 ·rw[akj]; simp[Complex.cos_ofReal_re]
 ·rw[𝓭]; simp[Complex.sin_ofReal_re]
lemma aeq (x:ℝ):Ñ (1+x^2) ≤ x^2:=by
 have:=Ϲ (show (0:ℝ)<1+x^2 by positivity)
 linarith
lemma aer (criticalBound : Fleet687.Analysis.CriticalGrowth) :∃ E:ℝ,0<E∧∀ T:ℝ,Ù 8 ≤ T → ∀ z a1 a2:ℝ,
  1/2 ≤ z → z ≤ 1 → a1 ≤ a2 → ((9 ≤ a1∧a2 ≤ T+1)∨(-(T+1) ≤ a1∧a2 ≤ -9)) → 
  ∀ θ:ℝ,∫ j in a1..a2,
   Ñ (1+‖ć ⌈T⌉₊ (ü (3+j*I) (3-z) θ)‖^2) ≤ 
    E*Ñ T^4*max 1 (T^((133:ℝ)/50*(1-z))):=by
 obtain ⟨E,x9,hC⟩:=akp criticalBound
 refine ⟨E,x9,λ T V z a1 a2 uu hs2 ha G θ ↦ ?_⟩
 obtain ⟨hT1,hL8⟩:=Ὧ V
 set R:=3-z with Y
 set u:=3+R*Ő θ with Z
 set c:=R*ľ θ with hc
 have bei:=Real.neg_one_le_cos θ
 have bcu:=Real.cos_le_one θ
 have aro:=sv θ
 have bcv:=Real.sin_le_one θ
 have hR2:2 ≤ R:=by rw[Y]; linarith
 have hR3:R ≤ 5/2:=by rw[Y]; linarith
 have x8:z ≤ u:=by rw[Z]; nlinarith
 have P:u ≤ 6:=by rw[Z]; nlinarith
 have Q:|c| ≤ R:=by
  rw[hc,Ἦ,Ċ (by linarith:(0:ℝ)<R)]
  exact mul_le_of_le_one_right (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩)
 have bcw:=abs_le.mp Q
 set X:=⌈T⌉₊
 have K:∀ j:ℝ,ü (3+j*I) R θ=(u:ℂ)+((j+c:ℝ):ℂ)*I:=by
  intro j; rw[akr]
 have te:∀ t:ℝ,6 ≤ |t| → (u:ℂ)+(t:ℂ)*I≠1:=by
  intro t W h
  have:=ĸ Complex.im h; simp at this
  rw[this] at W; simp at W; linarith
 have H:∀ j∈ἇ a1 a2,6 ≤ |j+c|:=by
  intro j B
  rw[Ἷ ha] at B
  rcases G with ⟨A,D⟩ | ⟨A,D⟩
  ·rw[Ċ (by linarith[B.1])]; linarith[B.1]
  ·rw[Ϟ (by linarith[B.2])]; linarith[B.2]
 have wv:è (λ j:ℝ ↦ ‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2)
   (ἇ a1 a2):=by
  have hcm:â (λ j:ℝ ↦ (u:ℂ)+((j+c:ℝ):ℂ)*I):=by fun_prop
  have wd:𝔦 (λ j:ℝ ↦ (u:ℂ)+((j+c:ℝ):ℂ)*I) (ἇ a1 a2)
    ({1}ᶜ:Set ℂ):=λ j B ↦ te _ (H j B)
  exact (((𝓦 X (U:=({1}ᶜ:Set ℂ)) (by simp)).comp hcm.continuousOn wd).norm).pow 2
 have ax7:è (λ j:ℝ ↦ Ñ (1+‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2))
   (ἇ a1 a2):=
  p3 (Ἢ.add wv) (λ _ _ ↦ by positivity)
 simp_rw[K]
 calc ∫ j in a1..a2,Ñ (1+‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2)
    ≤  ∫ j in a1..a2,‖ć X ((u:ℂ)+((j+c:ℝ):ℂ)*I)‖^2:=
       ᾼ ha ax7.intervalIntegrable wv.intervalIntegrable
        (λ j _ ↦ aeq _)
  _ = ∫ t in (a1+c)..(a2+c),‖ć X ((u:ℂ)+(t:ℂ)*I)‖^2:=
      intervalIntegral.integral_comp_add_right (λ t:ℝ ↦ ‖ć X ((u:ℂ)+(t:ℂ)*I)‖^2) c
  _ ≤ E*Ñ T^4*max 1 (T^((133:ℝ)/50*(1-u))):=by
      apply hC T V u (a1+c) (a2+c) (by linarith) P (by linarith)
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩
       ·left; linarith
       ·right; linarith
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩ <;> linarith
      ·rcases G with ⟨A,D⟩ | ⟨A,D⟩ <;> linarith
  _ ≤ _:=by
      have J:1 ≤ T:=by linarith
      have:T^((133:ℝ)/50*(1-u)) ≤ T^((133:ℝ)/50*(1-z)):=
       ĺ J (by linarith)
      have N:max 1 (T^((133:ℝ)/50*(1-u))) ≤ max 1 (T^((133:ℝ)/50*(1-z))):=
       max_le_max ì this
      have:0 ≤ E*Ñ T^4:=by positivity
      exact î N this
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma w9 {S f:Set ℂ} (d:f.Finite) (h:S ⊆ f):
  ∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ ρ∈f,(Ï Î ρ:ℝ):=by
 have j:S.Finite:=d.subset h
 rw[Ϛ _ j,Ϛ _ d]
 apply Ŷ
 ·intro x g; rw[Ğ] at g ⊢; exact h g
 ·intro _ _ _; positivity
lemma 𝖝 (σ a1 a2:ℝ):
  {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1 ≤ ρ.im∧ρ.im ≤ a2}.Finite:=by
 apply ((Ü (0:ℂ) (|a1|+|a2|+2)).inter_riemannZetaZeros_finite).subset
 rintro ρ ⟨h0,-,tu,adr,ahn⟩
 refine ⟨?_,h0⟩
 rw[á,Ί]
 have j:ρ.re<1:=by
  by_contra h'; exact ὅ (not_lt.mp h') h0
 have:=Ἣ ρ
 rw[Ċ tu] at this
 have g:|ρ.im| ≤ |a1|+|a2|:=by
  rw[ö]
  constructor
  ·linarith[𝕲 a1,Ŕ a2]
  ·linarith[ὡ a2,Ŕ a1]
 linarith
set_option maxHeartbeats 2000000 in
lemma aks (criticalBound : Fleet687.Analysis.CriticalGrowth) :∃ C2:ℝ,0<C2∧∀ T:ℝ,Ù 8 ≤ T → ∀ σ:ℝ,
  1/2+2/Ñ T ≤ σ → σ ≤ 1 → ∀ a1 a2:ℝ,a1+2 ≤ a2 → 
  ((9 ≤ a1∧a2 ≤ T+1)∨(-(T+1) ≤ a1∧a2 ≤ -9)) → 
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1},
   (Ï Î ρ:ℝ) ≤ 
   C2*Ñ T^6*T^((133:ℝ)/50*(1-σ)):=by
 obtain ⟨G,x9,hC⟩:=aer criticalBound
 refine ⟨9/2*(G*Ù 3+2),by positivity, ?_⟩
 intro T hT σ abi an7 a1 a2 ha y8
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 have ug:0<L:=by linarith
 set δ:=1/L with Y
 have ahu:0<δ:=by positivity
 have bej:δ ≤ 1/8:=by rw[Y,ħ ug (by norm_num)]; linarith
 have a43:2/L=2*δ:=by rw[Y]; ring
 rw[a43] at abi
 set K:=σ-δ with A
 set R:=3-K with hR
 set η:=å ((3-σ)*δ) with hη
 set r:=å ((3-σ)^2+η^2) with hr
 have bcx:2 ≤ 3-σ:=by linarith
 have bcy:3-σ ≤ 5/2:=by linarith
 have a44:η^2=(3-σ)*δ:=ᾲ (by positivity)
 have bek:0 ≤ η:=ϒ _
 have ank:η ≤ 1:=by
  rw[hη,show (1:ℝ)=å 1 by simp]
  exact ϝ (by nlinarith)
 have a01:δ ≤ η:=by
  rw[hη]
  apply 𝕵
  nlinarith
 have U:r^2=(3-σ)^2+η^2:=ᾲ (by positivity)
 have S:0<r:=ὀ.mpr (by positivity)
 have O:0<R:=by rw[hR,A]; linarith
 have hR3:R ≤ 3:=by rw[hR,A]; linarith
 have bel:R^2-r^2=(3-σ)*δ+δ^2:=by
  rw[U,a44,hR,A]; ring
 have ze:r<R:=by
  have:r^2<R^2:=by nlinarith
  exact (pow_lt_pow_iff_left₀ S.le O.le (by norm_num)).mp this
 have ur:δ/9 ≤ Ñ (R/r):=by
  have D:=ἠ (show 0<R/r by positivity)
  have B:1-(R/r)⁻¹=(R-r)/R:=by field_simp
  rw[B] at D
  have h3:(R-r)*(R+r)=R^2-r^2:=by ring
  have h4:δ/R ≤ R-r:=by
   rw[ĕ O]
   have:(R-r)*(R+r) ≤ (R-r)*(2*R):=by
    apply î (by linarith) (by linarith)
   nlinarith
  have h5:δ/9 ≤ (R-r)/R:=by
   rw[ħ (by norm_num) O]
   have:δ/R*R=δ:=by field_simp
   nlinarith
  linarith
 set X:ℕ:=⌈T⌉₊ with atu
 have hX1:(T:ℝ) ≤ X:=Ϡ T
 have hX2:2 ≤ X:=by
  have:(2:ℝ) ≤ X:=by linarith
  exact_mod_cast this
 have a02:1/2 ≤ K:=by rw[A]; linarith
 have a03:K ≤ 1:=by rw[A]; linarith
 have hQ:=hC T hT K a1 a2 a02 a03 (by linarith) y8
 have hci:=afl (X:=X) (σ:=σ) (η:=η) (r:=r) (R:=R) (a1:=a1) (a2:=a2)
  hX2 (ἰ ahu a01) S ze (by linarith)
  (by
   intro V Z
   rcases y8 with ⟨D,B⟩ | ⟨D,B⟩
   ·rw[Ċ (by linarith[Z.1])]; linarith[Z.1]
   ·rw[Ϟ (by linarith[Z.2])]; linarith[Z.2])
  (by
   intro V _ ρ h0 bcz tu um
   rw[á,Ņ]
   have w0:ρ.re<1:=by
    by_contra h'; exact ὅ (not_lt.mp h') h0
   have zr:‖ρ-(3+V*I)‖^2=(ρ.re-3)^2+(ρ.im-V)^2:=by
    rw[ ←  𝔶,Ή]; simp; ring
   have D:(ρ.re-3)^2 ≤ (3-σ)^2:=by nlinarith
   have B:(ρ.im-V)^2 ≤ η^2:=by
    rw[ ←  é]; exact Ĉ (Ŕ _) um 2
   have:‖ρ-(3+V*I)‖^2 ≤ r^2:=by rw[zr,U]; linarith
   exact (ὄ (ċ _) S.le (by norm_num)).mp this)
  (λ θ ↦ hQ θ)
 have uj:{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1} ⊆
   {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η}:=by
  rintro ρ ⟨h0,D,B,h3,h4⟩
  exact ⟨h0,D,B,by linarith,by linarith⟩
 have u6:=w9 (𝖝 σ (a1+η) (a2-η)) uj
 set N:=∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+1 ≤ ρ.im∧ρ.im ≤ a2-1},
  (Ï Î ρ:ℝ) with hN
 set W:=∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧a1+η ≤ ρ.im∧ρ.im ≤ a2-η},
  (Ï Î ρ:ℝ) with hN'
 have hN0:0 ≤ N:=by
  rw[hN]; exact ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 have av7:(a2-a1)*(2/(X:ℝ)^2) ≤ 1:=by
  have D:a2-a1 ≤ 2*T+2:=by rcases y8 with ⟨D,B⟩ | ⟨D,B⟩ <;> linarith
  have B:2/(X:ℝ)^2 ≤ 2/T^2:=by
   apply Ş (by norm_num) (by positivity)
   exact Ĉ (by linarith) hX1 2
  have h3:(2*T+2)*(2/T^2) ≤ 1:=by
   rw[rp,ō (by positivity)]; nlinarith
  calc (a2-a1)*(2/(X:ℝ)^2) ≤ (2*T+2)*(2/T^2):=
        Ď D B (by positivity) (by linarith)
   _ ≤ 1:=h3
 have ua:0<T:=by linarith
 have hTe:T^((133:ℝ)/50*(1-K))=Ù ((133:ℝ)/50)*T^((133:ℝ)/50*(1-σ)):=by
  have e:(133:ℝ)/50*(1-K)=(133:ℝ)/50*(1-σ)+(133/50)*(1/L):=by
   rw[A,Y]; ring
  have B:T^((133:ℝ)/50*(1/L))=Ù ((133:ℝ)/50):=by
   have h:=y3 (T:=T) (by linarith)
   rw[ ←  hL] at h
   rw[Ŵ,Ε ua.le,h,Real.exp_one_rpow]
  rw[e,œ ua,B]; ring
 have ax8:1 ≤ T^((133:ℝ)/50*(1-σ)):=
  Ἠ (by linarith) (by linarith)
 have he3:Ù ((133:ℝ)/50) ≤ Ù 3:=Ŏ.mpr (by norm_num)
 have hE1:1 ≤ Ù ((133:ℝ)/50):=qe (by norm_num)
 set P:=T^((133:ℝ)/50*(1-σ)) with hP
 have ar0:max 1 (T^((133:ℝ)/50*(1-K))) ≤ Ù 3*P:=by
  rw[hTe]
  apply max_le
  ·nlinarith
  ·exact ą he3 (by linarith)
 have hL4:1 ≤ L^4:=Β (by linarith)
 have hQ':G*L^4*max 1 (T^((133:ℝ)/50*(1-K))) ≤ G*L^4*(Ù 3*P):=
  î ar0 (Ģ x9.le (by positivity))
 have bem:W*(2*η)*Ñ (R/r) ≤ G*L^4*(Ù 3*P)+1:=by
  have:=hci; linarith
 have aah:N*(2*δ^2/9) ≤ W*(2*η)*Ñ (R/r):=by
  have D:2*δ^2/9 ≤ 2*η*Ñ (R/r):=by
   have:2*δ*(δ/9) ≤ 2*η*Ñ (R/r):=
    Ď (by linarith) ur (by positivity) (by linarith)
   linarith[show 2*δ*(δ/9)=2*δ^2/9 by ring]
  have B:N*(2*δ^2/9) ≤ N*(2*η*Ñ (R/r)):=
   î D hN0
  have h3:N*(2*η*Ñ (R/r)) ≤ W*(2*η*Ñ (R/r)):=
   ą u6 (Ģ (by positivity) (by linarith))
  linarith[show W*(2*η)*Ñ (R/r)=W*(2*η*Ñ (R/r)) by ring]
 have a45:δ^2*L^2=1:=by rw[Y]; field_simp
 have hP1:1 ≤ L^4*P:=by nlinarith
 have uq:N*(2*δ^2/9) ≤ (G*Ù 3+2)*(L^4*P):=by
  have:G*L^4*(Ù 3*P)+1 ≤ (G*Ù 3+2)*(L^4*P):=by nlinarith
  linarith
 have J:=î uq (show (0:ℝ) ≤ 9/2*L^2 by positivity)
 have e1:9/2*L^2*(N*(2*δ^2/9))=N*(δ^2*L^2):=by ring
 rw[e1,a45,ĝ] at J
 calc N ≤ 9/2*L^2*((G*Ù 3+2)*(L^4*P)):=J
  _=9/2*(G*Ù 3+2)*L^6*P:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma 𝓶 (σ T:ℝ):
  {ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T}.Finite:=by
 apply (𝖝 σ (-T) T).subset
 rintro ρ ⟨h0,h1,h2,h3⟩
 exact ⟨h0,h1,h2,by linarith[𝕲 ρ.im],by linarith[ὡ ρ.im]⟩
lemma als:∃ Ct:ℝ,0<Ct∧∀ T:ℝ,Ù 8 ≤ T → 
  ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},
   (Ï Î ρ:ℝ) ≤ Ct *T*Ñ T:=by
 set S5:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ 5}
 set A:=∑ᶠ ρ∈S5,(Ï Î ρ:ℝ) with hK5
 have ben:0 ≤ A:=ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 refine ⟨A+108,by positivity,λ T hT ↦ ?_⟩
 obtain ⟨hT1,hL8⟩:=Ὧ hT
 set L:=Ñ T with hL
 have ua:0<T:=by linarith
 set S:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T} with J
 have H:S.Finite:=𝓶 0 T
 set F:=H.toFinset
 rw[Ϛ _ H]
 rw[ ←  gm F (λ ρ ↦ |ρ.im|<5)]
 have P:∑ ρ∈F.filter (λ ρ ↦ |ρ.im|<5),(Ï Î ρ:ℝ) ≤ A:=by
  have V:S5.Finite:=𝓶 0 5
  rw[hK5,Ϛ _ V]
  apply Ŷ
  ·intro ρ s8
   simp only[ú,F,Ğ,J,Ἄ] at s8
   rw[Ğ]
   exact ⟨s8.1.1,s8.1.2.1,s8.1.2.2.1,s8.2.le⟩
  ·intro _ _ _; positivity
 set N:=⌈T⌉₊ with an5
 have hN1:(N:ℝ)<T+1:=ἳ ua.le
 have hN2:T ≤ (N:ℝ):=Ϡ T
 have wd:∀ ρ∈F.filter (λ ρ ↦ ¬ |ρ.im|<5),
   ⌊ρ.im⌋∈𝔫 (-(N:ℤ)-1) (N:ℤ):=by
  intro ρ s8
  simp only[ú,F,Ğ,J,Ἄ] at s8
  have hb:=abs_le.mp s8.1.2.2.2
  rw[ē]
  constructor
  ·have E:((-(N:ℤ)-1:ℤ):ℝ) ≤ ρ.im:=by push_cast; linarith
   have:=Int.floor_mono E
   rw[Int.floor_intCast] at this
   omega
  ·have:(⌊ρ.im⌋:ℝ) ≤ N:=by linarith[pc ρ.im]
   exact_mod_cast this
 rw[ ←  ὢ wd]
 have yu:∀ k∈𝔫 (-(N:ℤ)-1) (N:ℤ),
   ∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<5)).filter (λ ρ ↦ ⌊ρ.im⌋=k),
    (Ï Î ρ:ℝ) ≤ 36*L:=by
  intro k O
  by_cases te:((F.filter (λ ρ ↦ ¬ |ρ.im|<5)).filter (λ ρ ↦ ⌊ρ.im⌋=k)).Nonempty
  swap
  ·rw[Finset.not_nonempty_iff_eq_empty.mp te,ῆ]; positivity
  obtain ⟨ρ0,yw⟩:=te
  simp only[ú,F,Ğ,J,Ἄ] at yw
  set t:ℝ:=(k:ℝ)+1/2 with ht
  have x1:=pc ρ0.im
  have hk2:=nt ρ0.im
  rw[yw.2] at x1 hk2
  have ht4:4 ≤ |t|:=by
   have Q:=yw.1.2
   push Not at Q
   rcases ų 0 ρ0.im with tj | X
   ·rw[ġ tj] at Q; rw[Ċ (by linarith)]; linarith
   ·rw[Ϟ X] at Q; rw[Ϟ (by linarith)]; linarith
  have W:|t| ≤ T+2:=by
   rw[ē] at O
   have E:((-(N:ℤ)-1:ℤ):ℝ) ≤ k:=by exact_mod_cast O.1
   have h2:(k:ℝ) ≤ N:=by exact_mod_cast O.2
   push_cast at E
   rw[ö]; constructor <;> linarith
  have G:=Ê.𝖓 ht4
  set B:={ρ:ℂ | Î ρ=0∧ρ∈Ò ((3/2:ℂ)+t *I) (11/5)}
  have U:B.Finite:=by
   apply ((Ü _ _).inter_riemannZetaZeros_finite).subset
   rintro ρ ⟨h0,s8⟩; exact ⟨s8,h0⟩
  rw[Ϛ _ U] at G
  refine ī ?_ (G.trans ?_)
  ·apply Ŷ
   ·intro ρ s8
    simp only[ú,F,Ğ,J,Ἄ] at s8
    rw[Ğ]
    refine ⟨s8.1.1.1, ?_⟩
    rw[á,Ņ]
    have w0:ρ.re<1:=by
     by_contra h'; exact ὅ (not_lt.mp h') s8.1.1.1
    have Y:=pc ρ.im
    have hf2:=nt ρ.im
    rw[s8.2] at Y hf2
    have zr:‖ρ-((3/2:ℂ)+t *I)‖^2=(ρ.re-3/2)^2+(ρ.im-t)^2:=by
     rw[ ←  𝔶,Ή]; simp; ring
    have E:(ρ.re-3/2)^2 ≤ 9/4:=by nlinarith[s8.1.1.2.2.1]
    have h2:(ρ.im-t)^2 ≤ 1/4:=by rw[ht]; nlinarith
    have:‖ρ-((3/2:ℂ)+t *I)‖^2 ≤ (11/5)^2:=by rw[zr]; nlinarith
    exact (ὄ (ċ _) (by norm_num) (by norm_num)).mp this
   ·intro _ _ _; positivity
  ·
   have E:1800*t^2 ≤ T^3:=by
    have:t^2 ≤ (T+2)^2:=by
     rw[ ←  é]; exact Ĉ (Ŕ _) W 2
    nlinarith
   have h2:Ñ (1800*t^2) ≤ 3*L:=by
    have e:Ñ (T^3)=3*L:=by rw[ń,hL]; push_cast; ring
    rw[ ←  e]
    have t8:0<t^2:=by
     have:(0:ℝ)< |t|:=by linarith
     rw[ ←  é]; positivity
    exact ĥ (by positivity) E
   linarith
 have D:=đ yu
 rw[ķ,ᾴ,Ł] at D
 have hc:(((N:ℤ)+1-(-(N:ℤ)-1)).toNat:ℝ)=2*N+2:=by
  have:((N:ℤ)+1-(-(N:ℤ)-1))=((2*N+2:ℕ):ℤ):=by push_cast; ring
  rw[this,𝖃]; push_cast; ring
 rw[hc] at D
 have hTL:1 ≤ T*L:=by nlinarith
 have h3:(2*(N:ℝ)+2)*(36*L) ≤ 108*(T*L):=by nlinarith
 have h4:A ≤ A*(T*L):=by nlinarith
 calc _ ≤ A+(2*(N:ℝ)+2)*(36*L):=Ŝ P D
  _ ≤ A*(T*L)+108*(T*L):=by linarith
  _=(A+108)*T*L:=by ring
end É
namespace É
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
lemma xu {F:Finset ℂ} {f:Set ℂ} (d:f.Finite) (h:∀ ρ∈F,ρ∈f):
  ∑ ρ∈F,(Ï Î ρ:ℝ) ≤ 
   ∑ᶠ ρ∈f,(Ï Î ρ:ℝ):=by
 rw[Ϛ _ d]
 apply Ŷ
 ·intro x g; rw[Ğ]; exact h x g
 ·intro _ _ _; positivity
lemma aes {T σ:ℝ} (A:Ù 8 ≤ T) (hσ:σ<1/2+2/Ñ T):
  T ≤ Ù 6*T^((133:ℝ)/50*(1-σ)):=by
 obtain ⟨k,B⟩:=Ὧ A
 have j:0<T:=by linarith
 set L:=Ñ T with F
 have f:0<L:=by linarith
 have E:(1:ℝ)-6/L ≤ (133:ℝ)/50*(1-σ):=by
  have:(133:ℝ)/50*(1-σ)>=(133:ℝ)/50*(1/2-2/L):=by nlinarith
  have G:6/L ≤ 6/8:=by rw[ħ f (by norm_num)]; linarith
  have e:(133:ℝ)/50*(1/2-2/L)=133/100-(133/25)*(1/L):=by ring
  have H:(6:ℝ)/L=6*(1/L):=by ring
  have C:1/L ≤ 1/8:=by rw[ħ f (by norm_num)]; linarith
  nlinarith[show (0:ℝ)<1/L by positivity]
 have D:T^((1:ℝ)-6/L)=T*Ù (-6):=by
  have d:=y3 (T:=T) (by linarith)
  rw[ ←  F] at d
  rw[rg j,Ϸ,show (6:ℝ)/L=6*(1/L) by ring,Ŵ (6:ℝ),
   Ε j.le,d,Real.exp_one_rpow,ᾃ,ὸ]
 have q:T^((1:ℝ)-6/L) ≤ T^((133:ℝ)/50*(1-σ)):=
  ĺ (by linarith) E
 rw[D] at q
 have z:Ù 6*Ù (-6)=1:=by rw[ ←  Į]; simp
 calc T=Ù 6*(T*Ù (-6)):=by rw[Ŵ T, ←  ϋ,z,Œ]
  _ ≤ _:=by gcongr
lemma w843_density_exact (criticalBound : Fleet687.Analysis.CriticalGrowth) :
  ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 2 ≤ T →
   (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ=0 ∧ σ≤ρ.re ∧ 0<ρ.re ∧ |ρ.im|≤T},
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C*T^(((133:ℝ)/50)*(1-σ))*Real.log T^(6:ℝ) :=by
 obtain ⟨Q,hC2,Z⟩:=aks criticalBound
 obtain ⟨z,hCt,a46⟩:=als
 set S8:={ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ Ù 8}
 have V:S8.Finite:=𝓶 0 (Ù 8)
 set G:=∑ᶠ ρ∈S8,(Ï Î ρ:ℝ) with W
 have beo:0 ≤ G:=ᾰ (λ ρ ↦ ᾰ (λ _ ↦ by positivity))
 refine ⟨10*G+Ù 6*z+2*Q, by positivity, λ σ T hT ↦ ?_⟩
 set C:=10*G+Ù 6*z+2*Q with hC
 have x9:0 ≤ C:=by positivity
 set S:={ρ:ℂ | Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T} with hS
 have agw:S.Finite:=𝓶 σ T
 have ua:0<T:=by linarith
 have aax:0 ≤ Ñ T:=ĵ (by linarith)
 have hB:Ñ T^(6:ℝ)=Ñ T^(6:ℕ):=by
  rw[show (6:ℝ)=((6:ℕ):ℝ) by norm_num,ϊ]
 rw[hB]
 by_cases U:1 ≤ σ
 ·
  have ayb:S=∅:=by
   ext ρ
   simp only[hS,Ἄ,Set.mem_empty_iff_false,iff_false]
   rintro ⟨D,E,-,-⟩
   exact ὅ (by linarith) D
  rw[ayb,finsum_mem_empty]
  positivity
 push Not at U
 have hP1:1 ≤ T^((133:ℝ)/50*(1-σ)):=Ἠ (by linarith) (by linarith)
 rcases Ῐ T (Ù 8) with hTs | H
 ·
  have E:∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ G:=by
   rw[W]
   apply w9 V
   rintro ρ ⟨D,E,q,M⟩
   exact ⟨D,q.le,q,by linarith⟩
  have hl2:(1:ℝ)/10 ≤ Ñ T^6:=by
   have:=ὠ
   have q:Ñ 2 ≤ Ñ T:=ĥ (by norm_num) hT
   have:(0.69:ℝ)^6 ≤ Ñ T^6:=Ĉ (by norm_num) (by linarith) 6
   have M:(1:ℝ)/10 ≤ (0.69:ℝ)^6:=by norm_num
   linarith
  have R:10*G ≤ C:=by rw[hC]; have:=ĳ 6; nlinarith
  calc _ ≤ G:=E
   _=10*G*(1/10):=by ring
   _ ≤ C*(T^((133:ℝ)/50*(1-σ))*Ñ T^6):=by
       apply Ď R _ (by norm_num) x9
       nlinarith
   _=_:=by ring
 obtain ⟨hT1,hL8⟩:=Ὧ H
 set L:=Ñ T with hL
 have hL6:1 ≤ L^6:=Β (by linarith)
 have hX:1 ≤ L^6*T^((133:ℝ)/50*(1-σ)):=by nlinarith
 rcases Ῐ σ (1/2+2/L) with a47 | Y
 ·
  have E:∑ᶠ ρ∈S,(Ï Î ρ:ℝ) ≤ 
    ∑ᶠ ρ∈{ρ:ℂ | Î ρ=0∧(0:ℝ) ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T},
     (Ï Î ρ:ℝ):=by
   apply w9 (𝓶 0 T)
   rintro ρ ⟨D,E,q,M⟩
   exact ⟨D,q.le,q,M⟩
  have q:=a46 T H
  have M:=aes H a47
  have hLL:L ≤ L^6:=by
   have:1 ≤ L^5:=Β (by linarith)
   nlinarith
  have h4:z *T*L ≤ (Ù 6*z)*(T^((133:ℝ)/50*(1-σ))*L^6):=by
   have h5:z *T ≤ z *(Ù 6*T^((133:ℝ)/50*(1-σ))):=
    î M hCt.le
   have h6:z *T*L ≤ z *(Ù 6*T^((133:ℝ)/50*(1-σ)))*L^6:=
    Ď h5 hLL (by linarith) (by positivity)
   linarith[show z *(Ù 6*T^((133:ℝ)/50*(1-σ)))*L^6=
    (Ù 6*z)*(T^((133:ℝ)/50*(1-σ))*L^6) by ring]
  have hCe:Ù 6*z ≤ C:=by rw[hC]; linarith
  calc _ ≤ z *T*L:=E.trans q
   _ ≤ (Ù 6*z)*(T^((133:ℝ)/50*(1-σ))*L^6):=h4
   _ ≤ C*(T^((133:ℝ)/50*(1-σ))*L^6):=
       ą hCe (by positivity)
   _=_:=by ring
 ·
  set F:=agw.toFinset
  rw[Ϛ _ agw]
  rw[ ←  gm F (λ ρ ↦ |ρ.im|<10)]
  rw[ ←  gm (F.filter (λ ρ ↦ ¬ |ρ.im|<10))
   (λ ρ ↦ 0<ρ.im)]
  have u3:∀ ρ∈F,Î ρ=0∧σ ≤ ρ.re∧0<ρ.re∧|ρ.im| ≤ T:=by
   intro ρ s8; rw[Ğ] at s8; exact s8
  have aah:∑ ρ∈F.filter (λ ρ ↦ |ρ.im|<10),(Ï Î ρ:ℝ) ≤ G:=by
   rw[W]
   apply xu V
   intro ρ s8
   rw[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1
   have:(10:ℝ) ≤ Ù 8:=by
    have:=(Ὧ (le_refl (Ù 8))).1; linarith
   exact ⟨D,q.le,q,by linarith[s8.2]⟩
  have tj:=Z T H σ Y U.le 9 (T+1) (by linarith) (Or.inl ⟨ì,ì⟩)
  have ae9:=Z T H σ Y U.le (-(T+1)) (-9) (by linarith) (Or.inr ⟨ì,ì⟩)
  have hp:∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<10)).filter (λ ρ ↦ 0<ρ.im),
    (Ï Î ρ:ℝ) ≤ Q*L^6*T^((133:ℝ)/50*(1-σ)):=by
   refine ī (xu (𝖝 σ (9+1) (T+1-1)) ?_) tj
   intro ρ s8
   simp only[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1.1
   have J:=s8.1.2
   push Not at J
   rw[Ċ s8.2] at J M
   exact ⟨D,E,q,by linarith,by linarith⟩
  have hn:∑ ρ∈(F.filter (λ ρ ↦ ¬ |ρ.im|<10)).filter (λ ρ ↦ ¬ 0<ρ.im),
    (Ï Î ρ:ℝ) ≤ Q*L^6*T^((133:ℝ)/50*(1-σ)):=by
   refine ī (xu (𝖝 σ (-(T+1)+1) (-9-1)) ?_) ae9
   intro ρ s8
   simp only[ú] at s8
   obtain ⟨D,E,q,M⟩:=u3 ρ s8.1.1
   have J:=s8.1.2
   push Not at J
   have a06:ρ.im ≤ 0:=by have:=s8.2; push Not at this; exact this
   rw[abs_of_nonpos a06] at J M
   exact ⟨D,E,q,by linarith,by linarith⟩
  have R:G+2*Q ≤ C:=by
   rw[hC]; have:=ĳ 6; nlinarith
  calc _ ≤ G+(Q*L^6*T^((133:ℝ)/50*(1-σ))+
        Q*L^6*T^((133:ℝ)/50*(1-σ))):=Ŝ aah (Ŝ hp hn)
   _ ≤ (G+2*Q)*(L^6*T^((133:ℝ)/50*(1-σ))):=by nlinarith
   _ ≤ C*(L^6*T^((133:ℝ)/50*(1-σ))):=
       ą R (by positivity)
   _=_:=by ring

#print axioms É.w843_density_exact
end É
end
