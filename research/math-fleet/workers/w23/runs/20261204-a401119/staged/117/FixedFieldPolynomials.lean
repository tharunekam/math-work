import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FixedFieldRange
import Mathlib

namespace MathFleet.W23.A401119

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

def goldBranchA {K : Type*} [Field K] (t : ℕ) : Set K:={x | (x^(2^t)+1)*x=1}

def goldBranchB {K : Type*} [Field K] (t : ℕ) : Set K:={x | (x+1)*x^(2^t)=1}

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

noncomputable def goldProjectivePolynomial (K : Type*) [CommRing K] (t : ℕ) : K[X] :=
  X^(2^t+1)+(X+1)

end

end MathFleet.W23.A401119
