import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldCycleField
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

def goldBranchB {K : Type*} [Field K] (t : ℕ) : Set K:={x | (x+1)*x^(2^t)=1}

end

section



theorem direction_pow_period_reduce {K : Type*} [Field K] {x : K} {N : ℕ} (hp : x^N=1) (a : ℕ) :
    x^a=x^(a%N) := calc
  _ = x^(a%N+N*(a/N)) := congrArg (fun i : ℕ=>x^i) (Nat.mod_add_div a N).symm
  _ = _ := by rw [pow_add,pow_mul,hp,one_pow,mul_one]

theorem direction_full_modEq_power {n a b : ℕ} (hn : n≠0) (ha : a≠0) (hb : b≠0)
    (hc : Nat.ModEq (2^n-1) a b) (x : GaloisField 2 n) : x^a=x^b := by
  classical
  by_cases hz : x=0
  · rw [hz,zero_pow ha,zero_pow hb]
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hp : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hz
  exact (direction_pow_period_reduce hp a).trans
    ((congrArg (fun i : ℕ=>x^i) hc).trans (direction_pow_period_reduce hp b).symm)

end

section

open OMA.S_oeis_a401119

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

theorem gold_frobenius_index_period {u : ℕ} (hu : 0 < u) (k : ℕ) (x : GaloisField 2 u) :
    x^(2^k)=x^(2^(k%u)) := by
  apply direction_full_modEq_power hu.ne' (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
  simpa only [Nat.ModEq,Nat.mul_one] using power_index_remainder u 1 k

theorem gold_order_three_exchange {K : Type*} [Field K] (S : K →+* K)
    (hs : ∀ x, S (S (S x))=x) (x : K) :
    ((S (S x)+1)*x=1 ∨ (x+1)*S (S x)=1) ↔ ((S x+1)*x=1 ∨ (x+1)*S x=1) := by
  constructor
  · rintro (h|h)
    · right;simpa only [map_add,map_mul,map_one,hs] using congrArg S h
    · left;simpa only [map_add,map_mul,map_one,hs] using congrArg S h
  · rintro (h|h)
    · right;simpa only [map_add,map_mul,map_one,hs] using congrArg S (congrArg S h)
    · left;simpa only [map_add,map_mul,map_one,hs] using congrArg S (congrArg S h)

theorem gold_branches_step {t k : ℕ} (ht : 0 < t) (hk : k%(3*t)=t ∨ k%(3*t)=2*t) :
    (goldBranchA k ∪ goldBranchB k : Set (GaloisField 2 (3*t)))=goldBranchA t ∪ goldBranchB t := by
  let K:=GaloisField 2 (3*t)
  let S:=iterateFrobenius K 2 t
  have hperiod (x : K) : S (S (S x))=x := by
    change ((x^(2^t))^(2^t))^(2^t)=x
    rw [←pow_mul,←pow_mul,←pow_add,←pow_add,show t+t+t=3*t by omega]
    let _ : Fintype K:=Fintype.ofFinite _
    have hc : Fintype.card K=2^(3*t) := by
      simpa only [K,Nat.card_eq_fintype_card] using GaloisField.card 2 (3*t) (by omega)
    rw [←hc,FiniteField.pow_card]
  ext x
  change ((x^(2^k)+1)*x=1 ∨ (x+1)*x^(2^k)=1) ↔ _
  rw [gold_frobenius_index_period (by omega) k x]
  rcases hk with h|h
  · rw [h];rfl
  · rw [h]
    have hf : x^(2^(2*t))=S (S x) := by
      change x^(2^(2*t))=(x^(2^t))^(2^t)
      rw [←pow_mul,←pow_add,show 2*t=t+t by omega]
    rw [hf]
    exact gold_order_three_exchange S hperiod x

end

section



theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem exists_nontrivial_cube_root {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ z : GaloisField 2 n, z ≠ 0 ∧ z ≠ 1 ∧ z ^ 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiv : 3 ∣ Nat.card (GaloisField 2 n)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 n (by omega : n ≠ 0)]
    exact three_dvd_mersenne_of_even heven
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 n)ˣ) 3 hdiv
  refine ⟨(u : GaloisField 2 n), u.ne_zero, ?_, ?_⟩
  · intro h
    have hu1 : u = 1 := Units.ext h
    simp [hu1] at hu
  · have hu3 : u ^ 3 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 n)ˣ => (v : GaloisField 2 n)) hu3
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

end

end MathFleet.W23.A401119
