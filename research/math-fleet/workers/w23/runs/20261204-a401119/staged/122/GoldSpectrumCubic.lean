import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldSpectrumField
import FleetResearch.W23.A401119.GoldSpectrumFrobenius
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

section

open OMA.S_oeis_a401119
open Polynomial

theorem gold_branch_translate {K : Type*} [Field K] [CharP K 2] (t : ℕ) :
    (fun x : K=>x+1) '' goldBranchA t=goldBranchB t := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change ((y+1)+1)*(y+1)^(2^t)=1
    rw [CharTwo.add_cancel_right,add_pow_char_pow,one_pow,mul_comm]
    exact hy
  · intro h
    refine ⟨x+1,?_,CharTwo.add_cancel_right x 1⟩
    change ((x+1)^(2^t)+1)*(x+1)=1
    rw [add_pow_char_pow,one_pow,CharTwo.add_cancel_right,mul_comm]
    exact h

theorem gold_branches_meet {K : Type*} [Field K] [CharP K 2] {t : ℕ}
    (ht : Even t) (x : K) : x∈goldBranchA t ∩ goldBranchB t ↔ x*(x+1)=1 := by
  constructor
  · rintro ⟨ha,hb⟩
    change (x^(2^t)+1)*x=1 at ha
    change (x+1)*x^(2^t)=1 at hb
    have he : x=x^(2^t) :=by linear_combination ha-hb
    calc
      x*(x+1)=(x^(2^t)+1)*x := by rw [←he,mul_comm]
      _=1:=ha
  · intro h
    have hsq : x^2=x+1 := by
      have e:=congrArg (fun v:K=>v+x) h
      simpa only [mul_add,mul_one,add_assoc,CharTwo.add_self_eq_zero,add_zero,pow_two,add_comm 1 x] using e
    have h3 : x^3=1:=by rw [pow_succ,hsq,mul_comm];exact h
    have hmod : Nat.ModEq 3 (2^t) 1 := by
      obtain ⟨r,e⟩:=three_dvd_mersenne_of_even ht
      have hp:=Nat.two_pow_pos t
      have he : 2^t=3*r+1:=by omega
      rw [he]
      change (3*r+1)%3=1%3
      simp
    have hv : x^(2^t)=x := by simpa only [pow_one] using pow_eq_pow_of_modEq hmod h3
    constructor <;> change _=1 <;> rw [hv,mul_comm] <;> exact h

theorem finite_field_factor_root_count {K : Type*} [Field K] [Fintype K] (P : K[X])
    (hP : P ∣ X^(Fintype.card K)-X) : Set.ncard {x : K | P.eval x=0}=P.natDegree := by
  rw [finite_field_exact_root_count]
  let A : K[X]:=X^(Fintype.card K)-X
  let G:=EuclideanDomain.gcd A P
  have ha : A≠0:=FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hp : P≠0:=fun h => ha (zero_dvd_iff.mp (h ▸ hP))
  have hga : G∣A:=EuclideanDomain.gcd_dvd_left A P
  have hg : G≠0:=fun h => ha (zero_dvd_iff.mp (h ▸ hga))
  exact le_antisymm (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right A P) hp)
    (natDegree_le_of_dvd (EuclideanDomain.dvd_gcd hP (dvd_refl P)) hg)

end

end MathFleet.W23.A401119
