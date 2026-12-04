import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem cubic_index_two_nonzero_residues {n k : ℕ} (hn : 0 < n)
    (hC : 3*Nat.gcd n k∣n) :
    k%(3*Nat.gcd n k)=Nat.gcd n k ∨ k%(3*Nat.gcd n k)=2*Nat.gcd n k := by
  let t:=Nat.gcd n k
  have ht : 0 < t:=Nat.gcd_pos_of_pos_left k hn
  have hpos : 0 < 3*t:=by omega
  have hh:=Nat.mod_add_div k (3*t)
  have hpiece : t∣3*t*(k/(3*t)):=(dvd_mul_left t 3).trans (dvd_mul_right _ _)
  have hR : t∣k%(3*t):=by
    rw [show k%(3*t)=k-(3*t)*(k/(3*t)) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right n k) hpiece
  obtain ⟨u,hu⟩:=hR
  have hl:=Nat.mod_lt k hpos
  rw [hu] at hl
  have hul : u < 3 := by
    by_contra! e
    have hh:=Nat.mul_le_mul_left t e
    rw [Nat.mul_comm t 3] at hh
    omega
  have hune : u≠0 := by
    intro e
    have hzero : k%(3*t)=0:=by rw [hu,e,Nat.mul_zero]
    have hd : 3*t∣t:=Nat.dvd_gcd hC (Nat.dvd_of_mod_eq_zero hzero)
    have := Nat.le_of_dvd ht hd
    omega
  change k%(3*t)=t ∨ k%(3*t)=2*t
  rcases (show u=1 ∨ u=2 by omega) with h|h
  · left;rw [hu,h,Nat.mul_one]
  · right;rw [hu,h,Nat.mul_comm]

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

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

open OMA.S_oeis_a401119

theorem even_gcd_for_negative_gold_unit {n k d : ℕ} (hn : Even n)
    (hM : 2^n-1∣d+(2^k+1)) (hu : Nat.Coprime d (2^n-1)) : Even (Nat.gcd n k) := by
  apply even_iff_two_dvd.mpr
  apply Nat.dvd_gcd (even_iff_two_dvd.mp hn)
  by_contra h
  have ho : Odd k:=Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he))
  obtain ⟨r,hr⟩:=ho
  have h4 : Nat.ModEq 3 4 1:=by decide
  have hpow : Nat.ModEq 3 (4^r) 1 := by simpa only [one_pow] using h4.pow r
  have he : 2^k=2*4^r := by
    rw [show k=2*r+1 by omega,pow_succ,pow_mul]
    ring
  have h3 : 3∣2^k+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [he]
    exact ((hpow.mul_left 2).add_right 1).trans (by decide)
  have hM3:=three_dvd_mersenne_of_even hn
  have hab:=hM3.trans hM
  have hh : 3∣d:=by
    have hsub:=Nat.dvd_sub hab h3
    rwa [Nat.add_sub_cancel] at hsub
  have := Nat.dvd_gcd hh hM3
  rw [hu.gcd_eq_one] at this
  exact (by decide : ¬3∣1) this

theorem gcd_three_step_divisibility (n k : ℕ) : Nat.gcd n (3*k) ∣ 3*Nat.gcd n k := by
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left n (3*k)).trans (dvd_mul_left _ _)) (Nat.gcd_dvd_right n (3*k))

theorem gcd_three_step_cases {n k : ℕ} (hn : 0 < n) :
    Nat.gcd n (3*k)=Nat.gcd n k ∨ Nat.gcd n (3*k)=3*Nat.gcd n k := by
  let t:=Nat.gcd n k
  let G:=Nat.gcd n (3*k)
  have ht : 0 < t:=Nat.gcd_pos_of_pos_left k hn
  have hbase : t∣G:=Nat.dvd_gcd (Nat.gcd_dvd_left n k) ((Nat.gcd_dvd_right n k).trans (dvd_mul_left _ _))
  obtain ⟨u,hu⟩:=hbase
  obtain ⟨v,hv⟩:=gcd_three_step_divisibility n k
  change 3*t=G*v at hv
  rw [hu,Nat.mul_assoc,Nat.mul_comm 3 t] at hv
  have hvv : 3=u*v:=mul_left_cancel₀ ht.ne' hv
  have hs : u∣3:=⟨v,hvv⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hs with h|h
  · left;change G=t;rw [hu,h,Nat.mul_one]
  · right;change G=3*t;rw [hu,h,Nat.mul_comm]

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

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem finite_field_exact_root_count {K : Type*} [Field K] [Fintype K] (B : K[X]) :
    Set.ncard {x : K | B.eval x=0} =
      (EuclideanDomain.gcd (X^(Fintype.card K)-X) B).natDegree := by
  classical
  let A : K[X]:=X^(Fintype.card K)-X
  let G:=EuclideanDomain.gcd A B
  have ha : A≠0:=FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hdiv : G ∣ A:=EuclideanDomain.gcd_dvd_left A B
  have hg : G≠0:=fun h => ha (zero_dvd_iff.mp (h ▸ hdiv))
  have hs : A.Splits:=by
    change (X^(Fintype.card K)-X : K[X]).Splits
    rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,←Finset.card_def,
      Finset.card_univ,FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  have hle:=Polynomial.roots.le_of_dvd ha hdiv
  change G.roots ≤ (X^(Fintype.card K)-X : K[X]).roots at hle
  rw [FiniteField.roots_X_pow_card_sub_X] at hle
  let S : Finset K:=⟨G.roots,Multiset.nodup_of_le hle Finset.univ.nodup⟩
  have eqs : {x : K | B.eval x=0}=(S:Set K) := by
    ext x
    change B.eval x=0 ↔ x∈G.roots
    rw [mem_roots hg]
    change B.eval x=0 ↔ G.eval x=0
    have ea : A.eval x=0:=by simp [A,FiniteField.pow_card]
    constructor
    · intro e
      dsimp [G]
      rw [EuclideanDomain.gcd_eq_gcd_ab,eval_add,eval_mul,eval_mul,ea,e,zero_mul,zero_mul,zero_add]
    · intro e
      obtain ⟨u,hu⟩:=EuclideanDomain.gcd_dvd_right A B
      change B=G*u at hu
      rw [hu,eval_mul,e,zero_mul]
  rw [eqs,Set.ncard_coe_finset]
  change G.roots.card=G.natDegree
  exact splits_iff_card_roots.mp (hs.of_dvd ha hdiv)

end

section

open OMA.S_oeis_a401119

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

end

end MathFleet.W23.A401119
