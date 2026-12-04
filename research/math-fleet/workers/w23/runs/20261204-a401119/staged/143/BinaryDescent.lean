import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.DescentTrace
import FleetResearch.W23.A401119.DescentTransfer
import FleetResearch.W23.A401119.DescentPolynomials
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial OMA.S_oeis_a401119

theorem binary_trace_polynomial_factor (n:ℕ) : binaryTracePolynomial n*(binaryTracePolynomial n+1)=
    (X^(2^n)-X:(ZMod 2)[X]) := by
  induction n with
  | zero => simp [binaryTracePolynomial]
  | succ n ih =>
    have h : binaryTracePolynomial (n+1)=binaryTracePolynomial n+X^(2^n) :=
      Finset.sum_range_succ _ _
    let T:=binaryTracePolynomial n
    let Z:=(X^(2^n):(ZMod 2)[X])
    have e2 : (2:(ZMod 2)[X])=0 := by norm_num
    have hpow : (X^(2^(n+1)):(ZMod 2)[X])=Z^2 := by
      dsimp [Z];rw [pow_succ 2 n,pow_mul]
    change T*(T+1)=Z-X at ih
    rw [h,hpow]
    change (T+Z)*(T+Z+1)=Z^2-X
    linear_combination ih+(T*Z+Z)*e2

theorem field_vanishing_polynomial_dvd {K:Type*} [Field K] [Fintype K] (p:K[X])
    (hp:∀ x:K,p.eval x=0) : (X^(Fintype.card K)-X:K[X])∣p := by
  classical
  by_cases hz:p=0
  · rw [hz];exact dvd_zero _
  let g:K[X]:=X^(Fintype.card K)-X
  have hcard:1 < Fintype.card K:=Fintype.one_lt_card
  have hd : (X:K[X]).degree < ((X:K[X])^(Fintype.card K)).degree := by
    rw [degree_X,degree_X_pow];exact_mod_cast hcard
  have hm : g.Monic := by
    change (X^(Fintype.card K)-X:K[X]).leadingCoeff=1
    rw [leadingCoeff_sub_of_degree_lt hd];simp
  have hg : g.natDegree=Fintype.card K := by
    dsimp [g];rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hcard),natDegree_X_pow]
  have hroots : g.roots=(Finset.univ:Finset K).val := FiniteField.roots_X_pow_card_sub_X K
  have hpge:=prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [hroots,hg];rfl)
  change g∣p
  rw [←hpge,Multiset.prod_X_sub_C_dvd_iff_le_roots hz,hroots,Multiset.le_iff_count]
  intro x
  have hone: (Finset.univ:Finset K).val.count x=1 :=
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)
  rw [hone]
  exact (Multiset.count_pos.mpr ((mem_roots hz).mpr (hp x)))

theorem trace_polynomial_dvd_iff {n:ℕ} (hn:n≠0) (p:(GaloisField 2 n)[X]) :
    (binaryTracePolynomial n).map (algebraMap (ZMod 2) (GaloisField 2 n)) ∣ p ↔
      ∀ u:GaloisField 2 n, Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 → p.eval u=0 := by
  classical
  let K:=GaloisField 2 n
  letI : Fintype K:=Fintype.ofFinite _
  let f:=algebraMap (ZMod 2) K
  let T:K[X]:=(binaryTracePolynomial n).map f
  have ht (u:K) : T.eval u=f (Algebra.trace (ZMod 2) K u) := by
    rw [show T.eval u=(binaryTracePolynomial n).eval₂ f u from eval_map f u,
      binary_trace_polynomial_eval,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · rintro ⟨Q,rfl⟩ u hu
    change (T*Q).eval u=0
    rw [eval_mul,ht,hu,map_zero,zero_mul]
  · intro hp
    have hq:Fintype.card K=2^n := by
      simpa only [K,Nat.card_eq_fintype_card] using GaloisField.card 2 n hn
    have hT : T*(T+1)=(X^(Fintype.card K)-X:K[X]) := by
      have z:=congrArg (fun p:(ZMod 2)[X]=>p.map f) (binary_trace_polynomial_factor n)
      simpa only [T,hq,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_one,Polynomial.map_sub] using z
    have hT1 : T+1≠0 := by
      intro h
      have e:=congrArg (fun P:K[X]=>P.eval 0) h
      simp only [eval_add,ht,map_zero,eval_one,zero_add,eval_zero] at e
      exact one_ne_zero e
    have hv:=field_vanishing_polynomial_dvd (p*(T+1)) (by
      intro u
      rw [eval_mul,eval_add,eval_one,ht]
      by_cases h:Algebra.trace (ZMod 2) K u=0
      · rw [hp u h,zero_mul]
      · have h1:Algebra.trace (ZMod 2) K u=1 := by
          have hc:∀ x:ZMod 2,x≠0 → x=1:=by decide
          exact hc _ h
        rw [h1,map_one,CharTwo.add_self_eq_zero,mul_zero])
    rw [←hT] at hv
    obtain ⟨Q,hQ⟩:=hv
    refine ⟨Q,?_⟩
    apply mul_right_cancel₀ hT1
    calc
      p*(T+1)=T*(T+1)*Q:=hQ
      _=T*Q*(T+1):=by ring

theorem paired_quadratic_field_congruence {n:ℕ} (hn:n≠0) (d:ℕ) :
    diffUnif n d ≤ 4 ↔ ∃ A B:(GaloisField 2 n)[X],
      let f:=algebraMap (ZMod 2) (GaloisField 2 n)
      (binaryTracePolynomial n).map f ∣ X^2 - A.comp ((binaryPairPolynomial d).map f) -
        X*B.comp ((binaryPairPolynomial d).map f) := by
  rw [paired_quadratic_polynomial_certificate hn]
  apply exists_congr
  intro A
  apply exists_congr
  intro B
  dsimp only
  rw [trace_polynomial_dvd_iff hn]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  simp only [eval_sub,eval_mul,eval_X,eval_pow,eval_comp,eval_map,binary_pair_polynomial_eval]
  constructor <;> intro e <;> linear_combination e

end

section

open Polynomial OMA.S_oeis_a401119
variable {F K:Type*} [Field F] [Field K] [Algebra F K]

theorem coeff_retraction_coeff (l:K→ₗ[F]F) (p:K[X]) (j:ℕ) :
    (coeffRetraction l p).coeff j=l (p.coeff j) := by
  classical
  rw [coeffRetraction,Polynomial.sum_def,Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [coeff_monomial,Finsupp.single_apply,hi,Ne.symm hi]
  · intro hj
    have h:p.coeff j=0:=by simpa only [Polynomial.mem_support_iff,not_ne_iff] using hj
    simp [h]

theorem coeff_retraction_base (l:K→ₗ[F]F) (hl:l 1=1) (p:F[X]) :
    coeffRetraction l (p.map (algebraMap F K))=p := by
  ext i
  rw [coeff_retraction_coeff,coeff_map]
  have h:=l.map_smul (p.coeff i) (1:K)
  simpa [Algebra.smul_def,hl] using h

theorem coeff_retraction_C (l:K→ₗ[F]F) (a:K) : coeffRetraction l (C a)=C (l a) := by
  ext i
  by_cases hi:i=0 <;> simp [coeff_retraction_coeff,coeff_C,hi]

theorem coeff_retraction_add (l:K→ₗ[F]F) (p q:K[X]) :
    coeffRetraction l (p+q)=coeffRetraction l p+coeffRetraction l q := by
  ext i
  simp only [coeff_retraction_coeff,coeff_add,map_add]

theorem coeff_retraction_mul_base (l:K→ₗ[F]F) (p:K[X]) (q:F[X]) :
    coeffRetraction l (p * q.map (algebraMap F K))=coeffRetraction l p*q := by
  ext i
  simp only [coeff_retraction_coeff,coeff_mul,map_sum,coeff_map]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  simpa [Algebra.smul_def,mul_comm] using l.map_smul (q.coeff b) (p.coeff a)

theorem coeff_retraction_comp_base (l:K→ₗ[F]F) (p:K[X]) (q:F[X]) :
    coeffRetraction l (p.comp (q.map (algebraMap F K)))=(coeffRetraction l p).comp q := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.add_comp,coeff_retraction_add,ha,hb,coeff_retraction_add,Polynomial.add_comp]
  | monomial i a =>
    let f:=algebraMap F K
    have hmono : (monomial i a:K[X])=C a*(((X:F[X])^i).map f) := by simp
    have hproj : coeffRetraction l (monomial i a) = C (l a)*(X:F[X])^i := by
      rw [hmono,coeff_retraction_mul_base,coeff_retraction_C]
    rw [hproj,←C_mul_X_pow_eq_monomial]
    have he : (C a*(X:K[X])^i).comp (q.map f)=C a*(q.map f)^i := by simp
    rw [he]
    have hm : (q.map f)^i=(q^i).map f:=by simp
    change coeffRetraction l (C a*(q.map f)^i)=(C (l a)*X^i).comp q
    rw [hm,coeff_retraction_mul_base,coeff_retraction_C]
    simp

theorem coeff_retraction_sub (l:K→ₗ[F]F) (p q:K[X]) :
    coeffRetraction l (p-q)=coeffRetraction l p-coeffRetraction l q := by
  ext i
  simp only [coeff_retraction_coeff,coeff_sub,map_sub]

theorem quadratic_congruence_descends (l:K→ₗ[F]F) (hl:l 1=1) (T D:F[X]) (A B:K[X])
    (H:T.map (algebraMap F K) ∣ X^2-A.comp (D.map (algebraMap F K))-
       X*B.comp (D.map (algebraMap F K))) :
    T ∣ X^2-(coeffRetraction l A).comp D-X*(coeffRetraction l B).comp D := by
  let f:=algebraMap F K
  obtain ⟨Q,hQ⟩:=H
  refine ⟨coeffRetraction l Q,?_⟩
  have hs : ((X:F[X])^2).map f=(X:K[X])^2:=by simp
  have hx : (X:F[X]).map f=(X:K[X]):=by simp
  have z:=congrArg (coeffRetraction l) hQ
  change coeffRetraction l (X^2-A.comp (D.map f)-X*B.comp (D.map f))=
    coeffRetraction l (T.map f*Q) at z
  rw [mul_comm (T.map f) Q,mul_comm (X:K[X]) (B.comp _),←hs,←hx,
    coeff_retraction_sub,coeff_retraction_sub,coeff_retraction_base l hl,
    coeff_retraction_comp_base,coeff_retraction_mul_base,coeff_retraction_comp_base,
    coeff_retraction_mul_base] at z
  simpa only [mul_comm] using z

end

section

open Polynomial OMA.S_oeis_a401119

theorem binary_quadratic_congruence_iff {n:ℕ} (hn:n≠0) (d:ℕ) :
    diffUnif n d ≤ 4 ↔ ∃ A B:(ZMod 2)[X],binaryTracePolynomial n ∣
      X^2-A.comp (binaryPairPolynomial d)-X*B.comp (binaryPairPolynomial d) := by
  constructor
  · intro h
    let K:=GaloisField 2 n
    let F:=ZMod 2
    obtain ⟨A,B,hAB⟩:=(paired_quadratic_field_congruence hn d).mp h
    obtain ⟨c,hc⟩:=Algebra.trace_surjective F K 1
    let l:K→ₗ[F]F:={
      toFun:=fun z=>Algebra.trace F K (c*z)
      map_add':=by intro x y;rw [mul_add,map_add]
      map_smul':=by intro t x; change Algebra.trace F K (c*(t • x))=t • Algebra.trace F K (c*x)
                    rw [mul_smul_comm,map_smul] }
    have hl:l 1=1 := by change Algebra.trace F K (c*1)=1;simpa using hc
    exact ⟨coeffRetraction l A,coeffRetraction l B,quadratic_congruence_descends l hl
      (binaryTracePolynomial n) (binaryPairPolynomial d) A B hAB⟩
  · rintro ⟨A,B,h⟩
    exact binary_quadratic_certificate_sound hn d A B h

end

end MathFleet.W23.A401119
