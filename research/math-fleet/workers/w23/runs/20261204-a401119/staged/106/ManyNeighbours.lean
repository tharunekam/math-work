import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ManyRootsField
import FleetResearch.W23.A401119.ManyRootsWord
import FleetResearch.W23.A401119.ManyRootsCount
import Mathlib

namespace MathFleet.W23.A401119

section

variable {R : Type*} [CommRing R]

theorem packed_pow_sound (z : R) (h2 : (1:R)+1=0) {w : ℕ} (hw : 0 < w) (red a k d : ℕ)
    (hz : z^w = packedValue z w red) (hd : d < 2^k) :
    packedValue z w (packedPow w red a k d) = packedValue z w a ^ d := by
  induction k generalizing d with
  | zero =>
    have hd0 : d=0 := by simpa using hd
    simp [packedPow, hd0, packed_value_one z hw]
  | succ k ih =>
    have hdiv : d/2 < 2^k := by
      rw [pow_succ] at hd
      omega
    have he := ih (d/2) hdiv
    have hpow : (packedValue z w a ^ (d/2)) * (packedValue z w a ^ (d/2)) =
        packedValue z w a ^ (d/2+d/2) := (pow_add _ _ _).symm
    by_cases h : d%2=1
    · simp only [packedPow, h, if_true, packed_mul_sound z h2 w red _ _ hz, he, hpow,
        ← pow_succ]
      congr 1
      omega
    · have hh : d/2+d/2=d := by omega
      simp only [packedPow, h, if_false, packed_mul_sound z h2 w red _ _ hz, he, hpow, hh]

end

section

open Polynomial

theorem packed_value_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (w a : ℕ) : f (packedValue z w a) = packedValue (f z) w a := by
  induction w generalizing a with
  | zero => exact map_zero f
  | succ w ih =>
    change f ((if a.testBit 0 then 1 else 0)+z*packedValue z w (a/2)) =
      (if a.testBit 0 then 1 else 0) + f z * packedValue (f z) w (a/2)
    rw [map_add, map_mul, ih]
    cases a.testBit 0 <;> simp

theorem packed_value_variable {R : Type*} [CommRing R] (z : R) {w : ℕ}
    (hw : 2≤ w) : packedValue z w 2=z := by
  obtain ⟨k,hk⟩ : ∃ k, w=k+2 := ⟨w-2,by omega⟩
  rw [hk]
  change 0 + z * (1 + z * packedValue z k 0) = z
  rw [packed_value_zero]
  ring

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem packed_factor_divides_field_poly {K : Type*} [Field K] [CharP K 2] {w t red : ℕ}
    (hw : 2 ≤ w) (hc : packedPow w red 2 (t+1) (2^t)=2) :
    packedModelPolynomial K w red ∣ (X^(2^t)-X : K[X]) := by
  let f:=packedModelPolynomial K w red
  let z:=AdjoinRoot.root f
  have h2 : (1 : AdjoinRoot f)+1=0 := by
    simpa only [map_add,map_one,map_zero] using
      congrArg (AdjoinRoot.of f) (CharTwo.add_self_eq_zero (1:K))
  have hz : z^w=packedValue z w red := by
    apply sub_eq_zero.mp
    have hh:=AdjoinRoot.mk_self (f:=f)
    change AdjoinRoot.mk f (X^w-packedValue X w red)=0 at hh
    simpa only [map_sub,map_pow,packed_value_map,AdjoinRoot.mk_X] using hh
  have he : 2^t < 2^(t+1) := by rw [pow_succ];have := Nat.two_pow_pos t;omega
  have hh:=packed_pow_sound z h2 (by omega : 0 < w) red 2 (t+1) (2^t) hz he
  rw [hc,packed_value_variable z hw] at hh
  apply (AdjoinRoot.mk_eq_zero (f:=f)).mp
  simp only [map_sub,map_pow,AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr hh.symm

end

section

open Polynomial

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

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem many_neighbours_lower {t n d i g w red : ℕ} (ht : t≠0) (hn : n≠0)
    (hD : t∣n) (hs : Nat.ModEq g d (2^i)) (hc : manyNeighbourCheck t g w red=true) :
    w ≤ diffUnif n d := by
  classical
  let K:=GaloisField 2 t
  let _ : Fintype K:=Fintype.ofFinite K
  let P:=packedModelPolynomial K w red
  simp only [manyNeighbourCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨hw,hg⟩,hf,ha,hb⟩:=hc
  have hcard : Fintype.card K=2^t := by
    simpa only [K,Nat.card_eq_fintype_card] using GaloisField.card 2 t ht
  have hdiv : P ∣ X^(Fintype.card K)-X := by
    rw [hcard]
    exact packed_factor_divides_field_poly hw hf
  have hcnt:=finite_field_factor_root_count P hdiv
  have hdeg : P.natDegree=w:=packed_model_natDegree (by omega) red
  have hsub : {x : K | P.eval x=0} ⊆ differenceFiber d 1 1 := by
    intro x h
    change P.eval x=0 at h
    have hep:=packed_value_map (evalRingHom x) (X:K[X]) w red
    change eval x (packedValue X w red)=packedValue (eval x X) w red at hep
    rw [eval_X] at hep
    have hz : x^w=packedValue x w red := by
      apply sub_eq_zero.mp
      simpa only [P,packedModelPolynomial,eval_sub,eval_pow,eval_X,hep] using h
    have h2:=CharTwo.add_self_eq_zero (1:K)
    have hpos : 0 < w:=by omega
    have hA:=packed_pow_sound x h2 hpos red 2 t g hz hg
    have hB:=packed_pow_sound x h2 hpos red 3 t g hz hg
    have h3 : packedValue x w 3=x+1 := by
      change packedValue x w (2 ^^^ 1)=x+1
      rw [packed_value_xor x h2,packed_value_variable x hw,packed_value_one x hpos]
    rw [ha,packed_value_one x hpos,packed_value_variable x hw] at hA
    rw [hb,packed_value_one x hpos,h3] at hB
    change (x+1)^d+x^d=1
    rw [pow_eq_pow_of_modEq hs hA.symm,pow_eq_pow_of_modEq hs hB.symm,
      add_pow_char_pow,one_pow,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [hdeg] at hcnt
  exact hcnt ▸ (Set.ncard_le_ncard hsub).trans
    ((ncard_differenceFiber_le_diffUnif t d 1 1 one_ne_zero).trans (diffUnif_subfield_le ht hn hD d))

theorem many_neighbours_three_bounds {n d i : ℕ} (hn : n≠0) :
    ((24∣n ∧ Nat.ModEq 3133 d (2^i)) → 48 ≤ diffUnif n d) ∧
    ((30∣n ∧ Nat.ModEq 49981 d (2^i)) → 120 ≤ diffUnif n d) ∧
    ((36∣n ∧ Nat.ModEq 76627 d (2^i)) → 72 ≤ diffUnif n d) := by
  obtain ⟨a,b,c⟩:=many_neighbours_checked_factors
  exact ⟨fun h => many_neighbours_lower (by decide) hn h.1 h.2 a,
    fun h => many_neighbours_lower (by decide) hn h.1 h.2 b,
    fun h => many_neighbours_lower (by decide) hn h.1 h.2 c⟩

end

end MathFleet.W23.A401119
