import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NegativeProjectionField
import FleetResearch.W23.A401119.NegativeProjectionRoots
import FleetResearch.W23.A401119.NegativeProjectionWords
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial

theorem packed_model_natDegree {K : Type*} [Field K] {w : ℕ} (hw : 0< w) (red : ℕ) :
    (packedModelPolynomial K w red).natDegree=w := by
  have he := packed_value_natDegree_lt (K:=K) w red hw
  rw [packedModelPolynomial, natDegree_sub_eq_left_of_natDegree_lt (by
    rwa [natDegree_X_pow]), natDegree_X_pow]

theorem packed_model_exists_root_of_frob {n red : ℕ} (hn : 2≤ n)
    (hc : packedPow n red 2 (n+1) (2^n)=2) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  exact packed_model_exists_root hn hc (by
    rw [packed_model_natDegree (by omega : 0< n)]
    omega)

theorem packed_model_order_of_certificates {K : Type*} [Field K] [CharP K 2] {n red : ℕ}
    (hn : 2≤ n) (z : K) (hz : z^n=packedValue z n red)
    (hfull : packedPow n red 2 n (2^n-1)=1)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ 2^n-1 → ∃ t : ℕ,
      packedMul n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t=1) :
    orderOf z=2^n-1 := by
  have h2 := CharTwo.add_self_eq_zero (1:K)
  have hpos : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hs (d : ℕ) (hd : d<2^n) : packedValue z n (packedPow n red 2 n d) = z^d := by
    simpa only [packed_value_variable z hn] using
      packed_pow_sound z h2 (by omega : 0< n) red 2 n d hz hd
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [← hs (2^n-1) (by omega), hfull, packed_value_one z (by omega)]
  · intro p hp hd he
    obtain ⟨t,ht⟩ := hprime p hp hd
    have hh := packed_mul_sound z h2 n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t hz
    have hlt : (2^n-1)/p < 2^n := (Nat.div_le_self _ _).trans_lt (by omega)
    rw [ht, packed_value_one z (by omega), packed_value_xor z h2,
      hs _ hlt, packed_value_one z (by omega), he, h2, zero_mul] at hh
    exact one_ne_zero hh

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem neg_gold_rows_10 : 6 ≤ diffUnif 10 1018 ∧ 6 ≤ diffUnif 10 1006 := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=10) (red:=9) (by decide) packed10_model_checks.1
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 10) z hz packed10_model_checks.2.1
    (fun p hp hd => by
      obtain ⟨x,hx⟩:=packed10_prime_index hp hd
      exact ⟨x,beq_iff_eq.mp (List.all_eq_true.mp packed10_model_checks.2.2 (p,x) hx)⟩)
  have hi:=(packed_model_bijective (by decide) z hz ho).1
  have h0:=packed_collision_six (k:=10) (d:=1018) (b:=423) z (by decide : 0 < 10) hz hi [510,843,968] (by decide +kernel)
  have h1:=packed_collision_six (k:=10) (d:=1006) (b:=904) z (by decide : 0 < 10) hz hi [950,1010,152] (by decide +kernel)
  exact ⟨h0,h1⟩

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

end

section

open OMA.S_oeis_a401119

theorem negative_gold_residue {n d t k : ℕ} (ht : 2 ≤ t) (hD : t∣n)
    (hM : 2^n-1∣d+(2^k+1)) :
    d%(2^t-1)=(2^t-1)-(2^(k%t)+1) := by
  let M:=2^t-1
  have hr:=power_lt_modulus ht (Nat.mod_lt k (by omega : 0 < t))
  have hp : Nat.ModEq M (2^k) (2^(k%t)) := by
    simpa only [Nat.ModEq,Nat.mul_one] using power_index_remainder t 1 k
  have h0 : Nat.ModEq M (d+(2^k+1)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr ((subfield_mersenne_dvd hD).trans hM)
  have hR : Nat.ModEq M ((M-(2^(k%t)+1))+(2^(k%t)+1)) 0 := by
    rw [Nat.sub_add_cancel (by change 2^(k%t)+1 ≤ 2^t-1;omega)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have h:=Nat.ModEq.add_right_cancel (hp.add_right 1) (h0.trans hR.symm)
  change d%M=(M-(2^(k%t)+1))%M at h
  have hl : M-(2^(k%t)+1)< M:=by dsimp [M];omega
  exact h.trans (Nat.mod_eq_of_lt hl)

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_unit_residue {t n d : ℕ} (ht : 2 ≤ t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    d%(2^t-1) ∈ Finset.Icc 1 (2^t-2) ∧ Nat.gcd (d%(2^t-1)) (2^t-1)=1 := by
  have hu : Nat.gcd d (2^t-1) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (subfield_mersenne_dvd hdiv))
  have hr : Nat.gcd (d%(2^t-1)) (2^t-1)=1 := (Nat.mod_modEq d (2^t-1)).gcd_eq.trans hu
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hp : d%(2^t-1) ≠ 0 := by
    intro h
    rw [h, Nat.gcd_zero_left] at hr
    omega
  have hlt := Nat.mod_lt d (by omega : 0 < 2^t-1)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hr⟩

end

section

open OMA.S_oeis_a401119

theorem negative_gold_multiple_10_index {n d k : ℕ} (hn : 0 < n) (hD : 10∣n)
    (hd : d≠0) (hu : Nat.Coprime d (2^n-1)) (ha : diffUnif n d ≤ 4)
    (hM : 2^n-1∣d+(2^k+1)) : 10∣k := by
  have hr:=negative_gold_residue (t:=10) (by decide) hD hM
  change d%1023=1023-(2^(k%10)+1) at hr
  have hunit:=subfield_unit_residue (by decide : 2 ≤ 10) hD hu.gcd_eq_one
  change d%1023∈Finset.Icc 1 1022 ∧ Nat.Coprime (d%1023) 1023 at hunit
  have hpos:=Nat.ne_of_gt (Finset.mem_Icc.mp hunit.1).1
  have hb:=diffUnif_subfield_mod_le (by decide : 10≠0) hn.ne' hD d hd hpos
  change diffUnif 10 (d%1023) ≤ diffUnif n d at hb
  let j:Fin 10:=⟨k%10,Nat.mod_lt _ (by decide)⟩
  have hc:=neg_gold_chart_10 j (hr ▸ hunit.2)
  change k%10=0 ∨ ∃ r∈([1018, 1006]:List ℕ), ∃ i:Fin 10, 1023-(2^(k%10)+1)=(2^i.val*r)%1023 at hc
  rcases hc with h|⟨r,hrl,i,hi⟩
  · exact Nat.dvd_of_mod_eq_zero h
  · obtain ⟨q0,q1⟩:=neg_gold_rows_10
    have hrp : 0 < r:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrl
      omega
    have hneg : 6 ≤ diffUnif 10 r:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrl
      rcases hrl with rfl|rfl <;> assumption
    have he:=diffUnif_eq_of_frobenius_or_inverse_residue (t:=10) (d:=d%1023) (r:=r) (j:=i.val)
      (by decide) hpos hrp.ne' i.isLt (Or.inl (hr.trans hi))
    omega

theorem neg_gold_chart_14 : ∀ j : Fin 14,
    let e:=16383-(2^j.val+1)
    Nat.Coprime e 16383 → j.val=0 ∨
      ∃ r∈([16378, 16366, 16318]:List ℕ), ∃ i:Fin 14, e=(2^i.val*r)%16383 := by decide +kernel

def fourteenOrderChecks : List (ℕ × ℕ) := [(3,8648),(43,11854),(127,4380)]

set_option maxRecDepth 8000 in
theorem fourteen_model_checks : packedPow 14 43 2 15 16384 = 2 ∧ packedPow 14 43 2 14 16383 = 1 ∧
    fourteenOrderChecks.all (fun pt =>
      packedMul 14 43 ((packedPow 14 43 2 14 (16383/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem fourteen_prime_index {p : ℕ} (hp : p.Prime) (hd : p ∣ 16383) :
    ∃ x : ℕ, (p,x) ∈ fourteenOrderChecks := by
  have hm := hp.mem_primeFactors hd (by decide : (16383:ℕ) ≠ 0)
  have hset : (16383:ℕ).primeFactors = {3,43,127} := by decide +kernel
  rw [hset] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact ⟨8648,by decide⟩
  · exact ⟨11854,by decide⟩
  · exact ⟨4380,by decide⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem neg_gold_rows_14 : 6 ≤ diffUnif 14 16378 ∧ 6 ≤ diffUnif 14 16366 ∧ 6 ≤ diffUnif 14 16318 := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=14) (red:=43) (by decide) fourteen_model_checks.1
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 14) z hz fourteen_model_checks.2.1
    (fun p hp hd => by
      obtain ⟨x,hx⟩:=fourteen_prime_index hp hd
      exact ⟨x,beq_iff_eq.mp (List.all_eq_true.mp fourteen_model_checks.2.2 (p,x) hx)⟩)
  have hi:=(packed_model_bijective (by decide) z hz ho).1
  have h0:=packed_collision_six (k:=14) (d:=16378) (b:=9076) z (by decide : 0 < 14) hz hi [13670,16239,9163] (by decide +kernel)
  have h1:=packed_collision_six (k:=14) (d:=16366) (b:=6452) z (by decide : 0 < 14) hz hi [2377,12314,6460] (by decide +kernel)
  have h2:=packed_collision_six (k:=14) (d:=16318) (b:=14429) z (by decide : 0 < 14) hz hi [8729,4867,9993] (by decide +kernel)
  exact ⟨h0,h1,h2⟩

theorem negative_gold_multiple_14_index {n d k : ℕ} (hn : 0 < n) (hD : 14∣n)
    (hd : d≠0) (hu : Nat.Coprime d (2^n-1)) (ha : diffUnif n d ≤ 4)
    (hM : 2^n-1∣d+(2^k+1)) : 14∣k := by
  have hr:=negative_gold_residue (t:=14) (by decide) hD hM
  change d%16383=16383-(2^(k%14)+1) at hr
  have hunit:=subfield_unit_residue (by decide : 2 ≤ 14) hD hu.gcd_eq_one
  change d%16383∈Finset.Icc 1 16382 ∧ Nat.Coprime (d%16383) 16383 at hunit
  have hpos:=Nat.ne_of_gt (Finset.mem_Icc.mp hunit.1).1
  have hb:=diffUnif_subfield_mod_le (by decide : 14≠0) hn.ne' hD d hd hpos
  change diffUnif 14 (d%16383) ≤ diffUnif n d at hb
  let j:Fin 14:=⟨k%14,Nat.mod_lt _ (by decide)⟩
  have hc:=neg_gold_chart_14 j (hr ▸ hunit.2)
  change k%14=0 ∨ ∃ r∈([16378, 16366, 16318]:List ℕ), ∃ i:Fin 14, 16383-(2^(k%14)+1)=(2^i.val*r)%16383 at hc
  rcases hc with h|⟨r,hrl,i,hi⟩
  · exact Nat.dvd_of_mod_eq_zero h
  · obtain ⟨q0,q1,q2⟩:=neg_gold_rows_14
    have hrp : 0 < r:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrl
      omega
    have hneg : 6 ≤ diffUnif 14 r:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrl
      rcases hrl with rfl|rfl|rfl <;> assumption
    have he:=diffUnif_eq_of_frobenius_or_inverse_residue (t:=14) (d:=d%16383) (r:=r) (j:=i.val)
      (by decide) hpos hrp.ne' i.isLt (Or.inl (hr.trans hi))
    omega

theorem negative_gold_ten_fourteen_sieve {n d k : ℕ} (hn : 0 < n) (hd : d≠0)
    (hu : Nat.Coprime d (2^n-1)) (ha : diffUnif n d ≤ 4) (hM : 2^n-1∣d+(2^k+1)) :
    (10∣n → 10∣k) ∧ (14∣n → 14∣k) :=
  ⟨fun h=>negative_gold_multiple_10_index hn h hd hu ha hM,
    fun h=>negative_gold_multiple_14_index hn h hd hu ha hM⟩

end

end MathFleet.W23.A401119
