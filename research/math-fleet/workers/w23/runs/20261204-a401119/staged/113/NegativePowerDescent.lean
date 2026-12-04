import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NegativePowerField
import FleetResearch.W23.A401119.NegativePowerRoots
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

theorem frobenius_gcd_descent {n j k : ℕ} (hn : n≠0) (hk : Nat.gcd n j∣k)
    (x : GaloisField 2 n) (hx : x≠0) (hj : x^(2^j)=x) : x^(2^k)=x := by
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hnP : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hx
  have hpos : 0 < (2:ℕ)^j:=Nat.two_pow_pos _
  have hjP : x^(2^j-1)=1 := by
    apply mul_right_cancel₀ hx
    rw [←pow_succ,show 2^j-1+1=2^j by omega,one_mul,hj]
  have hd:=Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hnP) (orderOf_dvd_of_pow_eq_one hjP)
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hd
  obtain ⟨r,hr⟩:=hd.trans (subfield_mersenne_dvd hk)
  have hpk : x^(2^k-1)=1:=by rw [hr,pow_mul,pow_orderOf_eq_one,one_pow]
  have hp : 0 < (2:ℕ)^k:=Nat.two_pow_pos _
  calc
    x^(2^k)=x^((2^k-1)+1):=by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^k)]
    _ = x:=by rw [pow_succ,hpk,one_mul]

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

theorem moebius_three_edges {K : Type*} [Field K] [CharP K 2] {x y z w : K}
    (h1 : (x+1)*y=1) (h2 : (y+1)*z=1) (h3 : (z+1)*w=1) : w=x := by
  have hy : y≠0:=by intro e;rw [e,mul_zero] at h1;exact zero_ne_one h1
  have hz : z+1≠0:=by intro e;rw [e,zero_mul] at h3;exact zero_ne_one h3
  have hxy : x*y=y+1 := by
    have a:=congrArg (fun u : K=>u+y) h1
    simpa only [add_mul,one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero,add_comm 1 y] using a
  have hzx : z*x=x+1 := by
    apply mul_right_cancel₀ hy
    rw [mul_assoc,hxy,mul_comm z (y+1),h2,h1]
  apply mul_left_cancel₀ hz
  rw [h3,add_mul,one_mul,hzx,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem negative_gold_cubic_descent {K : Type*} [Field K] [CharP K 2]
    (S : K →+* K) (x : K) (h : (x+1)*S x=1 ∨ (S x+1)*x=1) :
    S (S (S x))=x := by
  rcases h with h|h
  · have h2:=congrArg S h
    simp only [map_mul,map_add,map_one] at h2
    have h3:=congrArg S h2
    simp only [map_mul,map_add,map_one] at h3
    exact moebius_three_edges h h2 h3
  · have h2:=congrArg S h
    simp only [map_mul,map_add,map_one] at h2
    have h3:=congrArg S h2
    simp only [map_mul,map_add,map_one] at h3
    exact (moebius_three_edges h3 h2 h).symm

end

end MathFleet.W23.A401119
