import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SieveField
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119
open Polynomial

theorem neighbour_gcd_zero_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (g : ℕ) (x : K) :
    (binaryNeighbourPolynomial g).eval₂ (algebraMap (ZMod 2) K) x=0 ↔
      x^g=1 ∧ (x+1)^g=1 := by
  let A : (ZMod 2)[X]:=X^g-1
  let B : (ZMod 2)[X]:=(X+1)^g-1
  let ev:=eval₂RingHom (algebraMap (ZMod 2) K) x
  have ha : ev A=x^g-1 := by simp [ev,A]
  have hb : ev B=(x+1)^g-1 := by simp [ev,B]
  change ev (EuclideanDomain.gcd A B)=0 ↔ _
  constructor
  · intro h
    obtain ⟨u,hu⟩:=EuclideanDomain.gcd_dvd_left A B
    obtain ⟨v,hv⟩:=EuclideanDomain.gcd_dvd_right A B
    constructor
    · apply sub_eq_zero.mp
      rw [←ha,hu,map_mul,h,zero_mul]
    · apply sub_eq_zero.mp
      rw [←hb,hv,map_mul,h,zero_mul]
  · rintro ⟨a,b⟩
    rw [EuclideanDomain.gcd_eq_gcd_ab,map_add,map_mul,map_mul,ha,hb,a,b,
      sub_self,zero_mul,zero_mul,zero_add]

theorem binary_neighbour_sieve_iff {t g : ℕ} (ht : 0 < t) :
    EuclideanDomain.gcd (binaryFieldPolynomial t) (binaryNeighbourPolynomial g) ∣
        binaryFieldPolynomial 2 ↔
      ∀ x : GaloisField 2 t, x^g=1 → (x+1)^g=1 → x^4=x := by
  rw [binary_field_gcd_dvd_iff ht.ne']
  have ev (x : GaloisField 2 t) :
      (binaryFieldPolynomial 2).eval₂ (algebraMap (ZMod 2) (GaloisField 2 t)) x=0 ↔ x^4=x := by
    simpa only [binaryFieldPolynomial,eval₂_sub,eval₂_pow,eval₂_X] using
      (sub_eq_zero : x^4-x=0 ↔ x^4=x)
  constructor
  · intro H x hx hy
    exact (ev x).mp (H x ((neighbour_gcd_zero_iff g x).mpr ⟨hx,hy⟩))
  · intro H x h
    obtain ⟨hx,hy⟩:=(neighbour_gcd_zero_iff g x).mp h
    exact (ev x).mpr (H x hx hy)

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem galoisField_pow_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) (x : GaloisField 2 n) :
    x ^ d = x ^ (d % (2 ^ n - 1)) := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  by_cases hx : x = 0
  · simp [hx, hd, hr]
  have hp : x ^ (2 ^ n - 1) = 1 := by
    simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn] using
      (FiniteField.pow_card_sub_one_eq_one x hx)
  calc
    x ^ d = x ^ (d % (2 ^ n - 1) + (2 ^ n - 1) * (d / (2 ^ n - 1))) :=
      congrArg (fun e : ℕ => x ^ e) (Nat.mod_add_div d (2 ^ n - 1)).symm
    _ = x ^ (d % (2 ^ n - 1)) := by
      rw [pow_add, pow_mul, hp, one_pow, mul_one]

end

section

open OMA.S_oeis_a401119

theorem degree_two_fiber_one_full {d : ℕ} (hd : d≠0) (hr : d%3≠0) :
    differenceFiber d (1 : GaloisField 2 2) 1=Set.univ := by
  ext x
  simp only [Set.mem_univ,iff_true]
  change (x+1)^d+x^d=1
  have hrem (z : GaloisField 2 2) : z^d=z^(d%3) :=
    galoisField_pow_mod 2 d (by decide) hd hr z
  rw [hrem (x+1),hrem x]
  have ht := Nat.mod_lt d (by decide : 0<3)
  have ha : d%3=1 ∨ d%3=2 := by omega
  rcases ha with h | h
  · rw [h,pow_one,pow_one,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  · rw [h]
    have hc : (2 : GaloisField 2 2)=0 := CharP.cast_eq_zero _ 2
    linear_combination (x^2+x)*hc

end

end MathFleet.W23.A401119
