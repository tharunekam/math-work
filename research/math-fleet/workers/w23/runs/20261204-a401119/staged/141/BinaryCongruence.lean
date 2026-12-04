import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.BinaryTrace
import FleetResearch.W23.A401119.BinaryPair
import FleetResearch.W23.A401119.BinaryEvaluation
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem normalized_trace_polynomial_fiber {n : ℕ} (hn : n≠0) (d : ℕ) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x+1)^d+x^d=b} =
      2*Set.ncard {u : GaloisField 2 n |
        Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 ∧ dicksonPairValue u d=b} := by
  rw [pair_center_fiber_twice]
  congr 2
  ext u
  change ((∃ x : GaloisField 2 n, x^2+x=u) ∧ dicksonPairValue u d=b) ↔ _
  rw [galoisField_artinSchreier_iff_algebraTrace hn]
  rfl

theorem diffUnif_le_four_iff_trace_polynomial_two {n : ℕ} (hn : n≠0) (d : ℕ) :
    diffUnif n d≤4 ↔ ∀ b : GaloisField 2 n,
      Set.ncard {u : GaloisField 2 n | Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 ∧
        dicksonPairValue u d=b} ≤ 2 := by
  constructor
  · intro h b
    have hh := (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans h
    change Set.ncard {x : GaloisField 2 n | (x+1)^d+x^d=b} ≤ 4 at hh
    rw [normalized_trace_polynomial_fiber hn] at hh
    omega
  · intro h
    rw [diffUnif_eq_normalized]
    apply csSup_le
    · exact ⟨_,0,rfl⟩
    · rintro k ⟨b,rfl⟩
      rw [normalized_trace_polynomial_fiber hn]
      have hh := h b
      omega

end

section

open OMA.S_oeis_a401119
open Polynomial

noncomputable def finiteValuePolynomial {K:Type*} [Field K] [Fintype K] (f:K→K) : K[X] :=
  ∑ b:K,C (f b)*(1-(X-C b)^(Fintype.card K-1))

theorem finite_subset_quadratic_iff {K:Type*} [Field K] [Fintype K] (s:Set K) :
    s.ncard ≤ 2 ↔ ∃ a b:K, ∀ x∈s,x^2=a+x*b := by
  classical
  constructor
  · intro hc
    have hsmall : s.toFinset.card ≤ 2:=by simpa using hc
    obtain ⟨u,hu,_,h2⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ s.toFinset)
      hsmall (by simpa only [Finset.card_univ] using (Fintype.one_lt_card : 1 < Fintype.card K))
    obtain ⟨p,q,_,he⟩:=Finset.card_eq_two.mp h2
    refine ⟨-(p*q),p+q,?_⟩
    intro x hx
    have H:=hu (Set.mem_toFinset.mpr hx)
    rw [he] at H
    rcases Finset.mem_insert.mp H with rfl|H
    · ring
    · have e:=Finset.mem_singleton.mp H
      rw [e];ring
  · rintro ⟨a,b,h⟩
    let P:K[X]:=X^2-X*C b-C a
    have hd:P.natDegree=2:=by dsimp [P];compute_degree!
    have hn:P≠0:=by intro e;rw [e,natDegree_zero] at hd;omega
    have hs : s ⊆ (P.roots.toFinset:Set K):=by
      intro x hx
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hn).mpr
      simp only [P,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
      linear_combination h x hx
    exact (Set.ncard_le_ncard hs).trans (by
      rw [Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hd))

theorem finite_value_polynomial_eval {K:Type*} [Field K] [Fintype K] (f:K→K) (x:K) :
    (finiteValuePolynomial f).eval x=f x := by
  classical
  have hp : Fintype.card K-1≠0 := by have h:=Fintype.one_lt_card (α:=K);omega
  simp only [finiteValuePolynomial,eval_finsetSum,eval_mul,eval_C,eval_sub,eval_one,eval_pow,eval_X]
  rw [Finset.sum_eq_single x]
  · simp [hp]
  · intro y _ hy
    rw [FiniteField.pow_card_sub_one_eq_one (x-y) (sub_ne_zero.mpr hy.symm),sub_self,mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem paired_quadratic_polynomial_certificate {n:ℕ} (hn:n≠0) (d:ℕ) :
    diffUnif n d ≤ 4 ↔ ∃ A B:(GaloisField 2 n)[X], ∀ u:GaloisField 2 n,
      Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 →
        u^2=A.eval (dicksonPairValue u d)+u*B.eval (dicksonPairValue u d) := by
  classical
  let K:=GaloisField 2 n
  let _ : Fintype K:=Fintype.ofFinite _
  let S:=fun b:K=>{u:K | Algebra.trace (ZMod 2) K u=0 ∧ dicksonPairValue u d=b}
  rw [diffUnif_le_four_iff_trace_polynomial_two hn]
  change (∀ b:K,(S b).ncard≤2) ↔ _
  constructor
  · intro h
    have he (b:K) : ∃ a c:K,∀ u∈S b,u^2=a+u*c:=
      (finite_subset_quadratic_iff (S b)).mp (h b)
    choose a c hac using he
    refine ⟨finiteValuePolynomial a,finiteValuePolynomial c,?_⟩
    intro u hu
    rw [finite_value_polynomial_eval,finite_value_polynomial_eval]
    exact hac _ u ⟨hu,rfl⟩
  · rintro ⟨A,B,h⟩ b
    apply (finite_subset_quadratic_iff (S b)).mpr
    refine ⟨A.eval b,B.eval b,?_⟩
    rintro u ⟨hu,e⟩
    simpa only [e] using h u hu

end

section

open Polynomial OMA.S_oeis_a401119

theorem binary_quadratic_certificate_sound {n:ℕ} (hn:n≠0) (d:ℕ) (A B:(ZMod 2)[X])
    (h:binaryTracePolynomial n ∣ X^2 - A.comp (binaryPairPolynomial d) -
      X * B.comp (binaryPairPolynomial d)) : diffUnif n d ≤ 4 := by
  let K:=GaloisField 2 n
  let f:=algebraMap (ZMod 2) K
  apply (paired_quadratic_polynomial_certificate hn d).mpr
  refine ⟨A.map f,B.map f,?_⟩
  intro u hu
  have ht : (binaryTracePolynomial n).eval₂ f u=0 := by
    rw [binary_trace_polynomial_eval,←algebraMap_trace_eq_asTraceSum hn,hu,map_zero]
  obtain ⟨Q,hQ⟩:=h
  have hv:=congrArg (fun p:(ZMod 2)[X]=>p.eval₂ f u) hQ
  simp only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_comp,binary_pair_polynomial_eval,
    ht,zero_mul] at hv
  simp only [eval_map]
  linear_combination hv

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

end MathFleet.W23.A401119
