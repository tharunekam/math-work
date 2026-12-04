import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NeighbourField
import FleetResearch.W23.A401119.NeighbourModel
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial

theorem packed_model_exists_root {n red : ℕ} (hn : 2≤ n)
    (hc : packedPow n red 2 (n+1) (2^n)=2)
    (hdeg : (packedModelPolynomial (GaloisField 2 n) n red).natDegree≠0) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  let K := GaloisField 2 n
  have hs : (X^(2^n : ℕ)-X : K[X]).Splits := by
    rw [← GaloisField.card 2 n (by omega)]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hp : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hnz : (X^(2^n : ℕ)-X : K[X])≠0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_X] at hh
    omega
  have hf := hs.of_dvd hnz (packed_model_polynomial_divides hn hc)
  obtain ⟨z,hz⟩ := hf.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne hdeg)
  refine ⟨z,sub_eq_zero.mp ?_⟩
  have he := packed_value_map (evalRingHom z) X n red
  change eval z (packedValue X n red) = packedValue (eval z X) n red at he
  rw [eval_X] at he
  simpa only [packedModelPolynomial, eval_sub, eval_pow, eval_X, he] using hz

theorem packed_value_natDegree_lt {K : Type*} [Field K] (w a : ℕ) (hw : 0< w) :
    (packedValue (X : K[X]) w a).natDegree< w := by
  induction w generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      cases h : a.testBit 0 <;> simp [packedValue,h]
    · have hlow := ih (a/2) (by omega)
      change ((if a.testBit 0 then (1:K[X]) else 0) + X*packedValue X k (a/2)).natDegree< k+1
      apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · cases h : a.testBit 0 <;> simp
      · have hmul := natDegree_mul_le (p:=(X : K[X])) (q:=packedValue X k (a/2))
        rw [natDegree_X] at hmul
        omega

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

end

section

open OMA.S_oeis_a401119

def unityNeighbourCheck (t g red inv : ℕ) : Bool :=
  decide (2 ≤ t ∧ 4 < 2^t ∧ g < 2^t) &&
    ((packedPow t red 2 (t+1) (2^t)==2) &&
    ((packedPow t red 2 t g==1) &&
    ((packedPow t red 3 t g==1) &&
     (packedMul t red ((packedPow t red 2 t 4) ^^^ 2) inv==1))))

theorem unity_neighbour_check_sound {t g red inv : ℕ} (hc : unityNeighbourCheck t g red inv=true) :
    ∃ x : GaloisField 2 t, x^g=1 ∧ (x+1)^g=1 ∧ x^4≠x := by
  simp only [unityNeighbourCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨ht,hfour,hg⟩,hf,ha,hb,hi⟩:=hc
  obtain ⟨x,hx⟩:=packed_model_exists_root_of_frob (n:=t) ht hf
  have h2:=CharTwo.add_self_eq_zero (1:GaloisField 2 t)
  have hpos : 0 < t:=by omega
  have hx3 : packedValue x t 3=x+1 := by
    change packedValue x t (2 ^^^ 1)=x+1
    rw [packed_value_xor x h2,packed_value_variable x ht,packed_value_one x hpos]
  have hA:=packed_pow_sound x h2 hpos red 2 t g hx hg
  have hB:=packed_pow_sound x h2 hpos red 3 t g hx hg
  rw [ha,packed_value_one x hpos,packed_value_variable x ht] at hA
  rw [hb,packed_value_one x hpos,hx3] at hB
  refine ⟨x,hA.symm,hB.symm,?_⟩
  intro he
  have hp:=packed_pow_sound x h2 hpos red 2 t 4 hx hfour
  rw [packed_value_variable x ht,he] at hp
  have hz:=packed_mul_sound x h2 t red ((packedPow t red 2 t 4) ^^^ 2) inv hx
  rw [hi,packed_value_one x hpos,packed_value_xor x h2,hp,packed_value_variable x ht,
    CharTwo.add_self_eq_zero,zero_mul] at hz
  exact one_ne_zero hz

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

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

end

end MathFleet.W23.A401119
