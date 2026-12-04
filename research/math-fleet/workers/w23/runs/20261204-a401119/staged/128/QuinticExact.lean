import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.QuinticExactField
import FleetResearch.W23.A401119.QuinticExactModels
import FleetResearch.W23.A401119.QuinticExactCounts
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

end

section

open OMA.S_oeis_a401119

theorem negative_gold_evaluation {n d k : ℕ} (hn : n≠0) (hM : 2^n-1∣d+(2^k+1))
    (x : GaloisField 2 n) (hx : x≠0) : x^d=(x*x^(2^k))⁻¹ := by
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hp : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨r,hr⟩:=hM
  apply mul_right_cancel₀ (mul_ne_zero hx (pow_ne_zero _ hx))
  rw [inv_mul_cancel₀ (mul_ne_zero hx (pow_ne_zero _ hx)),
    show x*x^(2^k)=x^(2^k+1) by rw [pow_succ,mul_comm],←pow_add,hr,pow_mul,hp,one_pow]

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem negative_quintic_clear {n d : ℕ} (hn : n≠0) (hM : 2^n-1∣d+5)
    (x : GaloisField 2 n) (hx : x≠0) (hx1 : x+1≠0) :
    ((x+1)^d+x^d)*(x^2+x)^5=(x^2+x)^2+(x^2+x)+1 := by
  let K:=GaloisField 2 n
  have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
  have hneg (z:K) (hz:z≠0) : z^d=(z^5)⁻¹ := by
    rw [negative_gold_evaluation (k:=2) hn hM z hz,show z*z^(2^2)=z^5 by ring]
  have hf : (x+1)^4=x^4+1 := by
    change (x+1)^(2^2)=x^(2^2)+1
    rw [add_pow_char_pow,one_pow]
  have hden : (x^2+x)^5=x^5*(x+1)^5 := by rw [←mul_pow];ring
  rw [hneg (x+1) hx1,hneg x hx,hden,add_mul,
    show ((x+1)^5)⁻¹*(x^5*(x+1)^5)=x^5*(((x+1)^5)⁻¹*(x+1)^5) by ring,
    show (x^5)⁻¹*(x^5*(x+1)^5)=((x^5)⁻¹*x^5)*(x+1)^5 by ring,
    inv_mul_cancel₀ (pow_ne_zero _ hx1),inv_mul_cancel₀ (pow_ne_zero _ hx),
    mul_one,one_mul,as_square_add,show (x+1)^5=(x+1)^4*(x+1) by ring,hf]
  linear_combination (x^5-x^2)*hc

theorem quintic_fiber_polynomial_bound {K:Type*} [Field K] [Finite K]
    (s:Set K) (P:K[X]) (hp:P≠0) (hdeg:P.natDegree≤10)
    (hroot:∀ x∈s,P.eval x=0) : s.ncard ≤ 10 := by
  classical
  have hs : s ⊆ (P.roots.toFinset:Set K):=by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroot x hx))
  exact (Set.ncard_le_ncard hs).trans (by
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg))

theorem negative_quintic_fiber_le_ten {n d:ℕ} (hn:n≠0) (hd:d≠0)
    (hM:2^n-1∣d+5) (b:GaloisField 2 n) :
    (differenceFiber d 1 b).ncard ≤ 10 := by
  let K:=GaloisField 2 n
  let T:K[X]:=X^2+X
  have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
  by_cases hb : b=1
  · subst b
    let P:K[X]:=T*(T+1)*(T^3+T+1)
    have hdeg : P.natDegree=10:=by dsimp [P,T];compute_degree!
    have hp : P≠0:=fun e=>by rw [e,natDegree_zero] at hdeg;omega
    apply quintic_fiber_polynomial_bound _ P hp hdeg.le
    intro x hx
    change (x+1)^d+x^d=1 at hx
    by_cases h0:x=0
    · simp [P,T,h0]
    by_cases h1:x+1=0
    · have ht : x^2+x=0:=by rw [show x^2+x=x*(x+1) by ring,h1,mul_zero]
      simp [P,T,ht]
    let t:=x^2+x
    have H:=negative_quintic_clear hn hM x h0 h1
    rw [hx,one_mul] at H
    change t^5=t^2+t+1 at H
    have hf : (t+1)^2*(t^3+t+1)=0 := by
      rw [as_square_add,one_pow]
      linear_combination H+(t^3+t^2+t+1)*hc
    have he : t*(t+1)*(t^3+t+1)=0 := by
      rcases mul_eq_zero.mp hf with h|h
      · have hh : t+1=0:=by by_contra e;exact (pow_ne_zero 2 e) h
        rw [hh,mul_zero,zero_mul]
      · rw [h,mul_zero]
    simpa only [P,T,eval_mul,eval_add,eval_pow,eval_X,eval_one] using he
  · let P:K[X]:=C b*T^5+(T^2+T+1)
    have hp:P≠0:=by
      intro e
      have H:=congrArg (Polynomial.eval (0:K)) e
      simpa [P,T] using H
    have hdeg:P.natDegree ≤ 10:=by dsimp [P,T];compute_degree
    apply quintic_fiber_polynomial_bound _ P hp hdeg
    intro x hx
    change (x+1)^d+x^d=b at hx
    have h0:x≠0:=by intro e;rw [e,zero_add,one_pow,zero_pow hd,add_zero] at hx;exact hb hx.symm
    have h1:x+1≠0:=by
      intro e
      have he:x=1:=CharTwo.add_eq_zero.mp e
      rw [e,zero_pow hd,he,one_pow,zero_add] at hx
      exact hb hx.symm
    have H:=negative_quintic_clear hn hM x h0 h1
    rw [hx] at H
    simp only [P,T,eval_mul,eval_add,eval_pow,eval_X,eval_one,eval_C,H,CharTwo.add_self_eq_zero]

theorem negative_quintic_uniformity_le_ten {n d:ℕ} (hn:n≠0) (hd:d≠0) (hM:2^n-1∣d+5) :
    diffUnif n d ≤ 10 := by
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨_,0,rfl⟩
  · rintro _ ⟨b,rfl⟩
    exact negative_quintic_fiber_le_ten hn hd hM b

end

section

open OMA.S_oeis_a401119

theorem negative_quintic_exact_multiple_10 {n d:ℕ} (hn:0 < n) (hD:10∣n) (hd:d≠0)
    (hM:2^n-1∣d+5) : diffUnif n d=10 := by
  have hr:=negative_gold_residue (n:=n) (d:=d) (k:=2) (t:=10) (by decide) hD hM
  change d%1023=1018 at hr
  have hpos : d%1023≠0:=by rw [hr];decide
  have h:=diffUnif_subfield_mod_le (by decide : 10≠0) hn.ne' hD d hd hpos
  change diffUnif 10 (d%1023) ≤ diffUnif n d at h
  rw [hr] at h
  exact le_antisymm (negative_quintic_uniformity_le_ten hn.ne' hd hM) (negative_quintic_ten_inputs_10.trans h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem negative_quintic_ten_inputs_14 : 10 ≤ diffUnif 14 16378 := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=14) (red:=43) (by decide) (by decide +kernel)
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 14) z hz (by decide +kernel) (by
    intro p hp hd
    have hm:=hp.mem_primeFactors hd (by decide : (2^14-1:ℕ)≠0)
    have he : (2^14-1:ℕ).primeFactors={3,43,127} := by decide +kernel
    rw [he] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨8648,by decide +kernel⟩
    · exact ⟨11854,by decide +kernel⟩
    · exact ⟨4380,by decide +kernel⟩)
  exact packed_collision_count (count:=10) (k:=14) (d:=16378) (b:=3975) z
    (by decide : 0 < 14) hz (packed_model_bijective (by decide) z hz ho).1
    [7806,8586,13002,14090,14900] (by decide +kernel)

theorem negative_quintic_exact_multiple_14 {n d:ℕ} (hn:0 < n) (hD:14∣n) (hd:d≠0)
    (hM:2^n-1∣d+5) : diffUnif n d=10 := by
  have hr:=negative_gold_residue (n:=n) (d:=d) (k:=2) (t:=14) (by decide) hD hM
  change d%16383=16378 at hr
  have hpos : d%16383≠0:=by rw [hr];decide
  have h:=diffUnif_subfield_mod_le (by decide : 14≠0) hn.ne' hD d hd hpos
  change diffUnif 14 (d%16383) ≤ diffUnif n d at h
  rw [hr] at h
  exact le_antisymm (negative_quintic_uniformity_le_ten hn.ne' hd hM) (negative_quintic_ten_inputs_14.trans h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem negative_quintic_ten_inputs_22 : 10 ≤ diffUnif 22 4194298 := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=22) (red:=3) (by decide) (by decide +kernel)
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 22) z hz (by decide +kernel) (by
    intro p hp hd
    have hm:=hp.mem_primeFactors hd (by decide : (2^22-1:ℕ)≠0)
    have he : (2^22-1:ℕ).primeFactors={3,23,89,683} := by decide +kernel
    rw [he] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact ⟨2166039,by decide +kernel⟩
    · exact ⟨1818062,by decide +kernel⟩
    · exact ⟨398559,by decide +kernel⟩
    · exact ⟨2680320,by decide +kernel⟩)
  exact packed_collision_count (count:=10) (k:=22) (d:=4194298) (b:=2797) z
    (by decide : 0 < 22) hz (packed_model_bijective (by decide) z hz ho).1
    [493306,637380,994508,2773000,2835450] (by decide +kernel)

theorem negative_quintic_exact_multiple_22 {n d:ℕ} (hn:0 < n) (hD:22∣n) (hd:d≠0)
    (hM:2^n-1∣d+5) : diffUnif n d=10 := by
  have hr:=negative_gold_residue (n:=n) (d:=d) (k:=2) (t:=22) (by decide) hD hM
  change d%4194303=4194298 at hr
  have hpos : d%4194303≠0:=by rw [hr];decide
  have h:=diffUnif_subfield_mod_le (by decide : 22≠0) hn.ne' hD d hd hpos
  change diffUnif 22 (d%4194303) ≤ diffUnif n d at h
  rw [hr] at h
  exact le_antisymm (negative_quintic_uniformity_le_ten hn.ne' hd hM) (negative_quintic_ten_inputs_22.trans h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem negative_quintic_ten_inputs_6 : 10 ≤ diffUnif 6 58 := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=6) (red:=3) (by decide) (by decide +kernel)
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 6) z hz (by decide +kernel) (by
    intro p hp hd
    have hm:=hp.mem_primeFactors hd (by decide : (2^6-1:ℕ)≠0)
    have he : (2^6-1:ℕ).primeFactors={3,7} := by decide +kernel
    rw [he] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ⟨59,by decide +kernel⟩
    · exact ⟨15,by decide +kernel⟩)
  exact packed_collision_count (count:=10) (k:=6) (d:=58) (b:=1) z
    (by decide : 0 < 6) hz (packed_model_bijective (by decide) z hz ho).1
    [0,14,22,24,58] (by decide +kernel)

theorem negative_quintic_exact_multiple_6 {n d:ℕ} (hn:0 < n) (hD:6∣n) (hd:d≠0)
    (hM:2^n-1∣d+5) : diffUnif n d=10 := by
  have hr:=negative_gold_residue (n:=n) (d:=d) (k:=2) (t:=6) (by decide) hD hM
  change d%63=58 at hr
  have hpos : d%63≠0:=by rw [hr];decide
  have h:=diffUnif_subfield_mod_le (by decide : 6≠0) hn.ne' hD d hd hpos
  change diffUnif 6 (d%63) ≤ diffUnif n d at h
  rw [hr] at h
  exact le_antisymm (negative_quintic_uniformity_le_ten hn.ne' hd hM) (negative_quintic_ten_inputs_6.trans h)

theorem negative_quintic_exact_projection {n d:ℕ} (hn:0 < n) (hd:d≠0)
    (hM:2^n-1∣d+5) (hD:6∣n ∨ 10∣n ∨ 14∣n ∨ 22∣n) : diffUnif n d=10 := by
  rcases hD with h|h|h|h
  · exact negative_quintic_exact_multiple_6 hn h hd hM
  · exact negative_quintic_exact_multiple_10 hn h hd hM
  · exact negative_quintic_exact_multiple_14 hn h hd hM
  · exact negative_quintic_exact_multiple_22 hn h hd hM

end

end MathFleet.W23.A401119
