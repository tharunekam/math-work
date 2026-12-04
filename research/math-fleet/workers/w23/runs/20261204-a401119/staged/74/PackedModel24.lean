import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PackedBinary
import Mathlib

/-! The primitive polynomial used by w10's archived 24-bit certificates.
The proof of the model is independent of the recorded derivative data.
The same packed soundness theorem is used first in an arbitrary quotient,
then in the canonical finite field. -/

namespace MathFleet.W23.A401119

open Polynomial

theorem packed24_value_X {R : Type*} [CommRing R] (z : R) : packedValue z 24 2 = z := by
  change 0 + z * (1 + z * packedValue z 22 0) = z
  rw [packed_value_zero]
  ring

theorem packed24_value_reduction {R : Type*} [CommRing R] (z : R) :
    packedValue z 24 27 = z^4+z^3+z+1 := by
  change 1 + z * (1 + z * (0 + z * (1 + z * (1 + z * packedValue z 19 0)))) = _
  rw [packed_value_zero]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem packed24_frobenius_word : packedPow 24 27 2 25 (2^24) = 2 := by decide +kernel

theorem packed24_frobenius_relation {R : Type*} [CommRing R] (z : R) (h2 : (1:R)+1=0)
    (hz : z^24=z^4+z^3+z+1) : z^(2^24 : ℕ)=z := by
  have hp := packed_pow_sound z h2 (by decide : 0 < 24) 27 2 25 (2^24)
    (hz.trans (packed24_value_reduction z).symm) (by decide)
  rw [packed24_frobenius_word, packed24_value_X] at hp
  exact hp.symm

noncomputable def packed24Polynomial (R : Type*) [CommRing R] : R[X] :=
  X^24 - (X^4+X^3+X+1)

theorem packed24_polynomial_divides (K : Type*) [Field K] [CharP K 2] :
    packed24Polynomial K ∣ (X^(2^24 : ℕ)-X : K[X]) := by
  let f := packed24Polynomial K
  let z := AdjoinRoot.root f
  have h2 : (1 : AdjoinRoot f) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (AdjoinRoot.of f) (CharTwo.add_self_eq_zero (1 : K))
  have hz : z^24 = z^4+z^3+z+1 := by
    apply sub_eq_zero.mp
    have hm := AdjoinRoot.mk_self (f:=f)
    change AdjoinRoot.mk f (X^24-(X^4+X^3+X+1))=0 at hm
    simpa only [map_sub, map_add, map_pow, map_one, AdjoinRoot.mk_X] using hm
  apply (AdjoinRoot.mk_eq_zero (f := f)).mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr (packed24_frobenius_relation z h2 hz)

theorem packed24_exists_root :
    ∃ z : GaloisField 2 24, z^24=z^4+z^3+z+1 := by
  let K := GaloisField 2 24
  have hs : (X^(2^24 : ℕ)-X : K[X]).Splits := by
    rw [← GaloisField.card 2 24 (by decide : (24:ℕ)≠0)]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hn : (X^(2^24 : ℕ)-X : K[X])≠0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    norm_num at hh
  have hf : (packed24Polynomial K).Splits := hs.of_dvd hn (packed24_polynomial_divides K)
  have hdeg : (packed24Polynomial K).natDegree=24 := by
    unfold packed24Polynomial
    compute_degree <;> norm_num
  obtain ⟨z,hz⟩ := hf.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne (by
    rw [hdeg]
    decide))
  refine ⟨z, sub_eq_zero.mp ?_⟩
  simpa only [packed24Polynomial, eval_sub, eval_add, eval_pow, eval_X, eval_one] using hz

def packed24OrderChecks : List (ℕ × ℕ) :=
  [(3,4174),(5,12030347),(7,279373),(13,11011515),(17,6156466),(241,6028929)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed24_order_table :
    packedPow 24 27 2 24 16777215 = 1 ∧
      packed24OrderChecks.all (fun pt =>
        packedMul 24 27 ((packedPow 24 27 2 24 (16777215 / pt.1)) ^^^ 1) pt.2 == 1) =
          true := by
  decide +kernel

theorem packed24_prime_check_index {p : ℕ} (hp : p.Prime) (hd : p ∣ 16777215) :
    ∃ t : ℕ, (p,t) ∈ packed24OrderChecks := by
  have hm := hp.mem_primeFactors hd (by decide : (16777215:ℕ)≠0)
  have ht : (16777215:ℕ).primeFactors={3,5,7,13,17,241} := by decide +kernel
  rw [ht] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4174,by decide⟩
  · exact ⟨12030347,by decide⟩
  · exact ⟨279373,by decide⟩
  · exact ⟨11011515,by decide⟩
  · exact ⟨6156466,by decide⟩
  · exact ⟨6028929,by decide⟩

theorem packed24_root_order {K : Type*} [Field K] [CharP K 2] (z : K)
    (hz : z^24=z^4+z^3+z+1) : orderOf z=16777215 := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  have hr := hz.trans (packed24_value_reduction z).symm
  have hs (d : ℕ) (hd : d < 2^24) :
      packedValue z 24 (packedPow 24 27 2 24 d) = z^d := by
    simpa only [packed24_value_X] using
      packed_pow_sound z h2 (by decide : 0 < 24) 27 2 24 d hr hd
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [← hs 16777215 (by decide), packed24_order_table.1, packed_value_one z (by decide)]
  · intro p hp hd he
    obtain ⟨t,ht⟩ := packed24_prime_check_index hp hd
    have htab := List.all_eq_true.mp packed24_order_table.2 (p,t) ht
    have hpz : packedMul 24 27 ((packedPow 24 27 2 24 (16777215/p)) ^^^ 1) t = 1 :=
      beq_iff_eq.mp htab
    have hfold := packed_mul_sound z h2 24 27 ((packedPow 24 27 2 24 (16777215/p)) ^^^ 1) t hr
    have hlt : 16777215 / p < 2^24 :=
      (Nat.div_le_self _ _).trans_lt (by decide : 16777215 < 2^24)
    rw [hpz, packed_value_one z (by decide), packed_value_xor z h2,
      hs _ hlt, packed_value_one z (by decide), he, h2, zero_mul] at hfold
    exact one_ne_zero hfold

theorem packed24_root_bijective (z : GaloisField 2 24)
    (hz : z^24=z^4+z^3+z+1) :
    Function.Bijective (fun a : Fin (2^24) => packedValue z 24 a.val) := by
  classical
  let K := GaloisField 2 24
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Nat.card K=2^24 := GaloisField.card 2 24 (by decide)
  have ho := packed24_root_order z hz
  have hn : z≠0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  let u : Kˣ := Units.mk0 z hn
  have hu : orderOf u=16777215 := (orderOf_units (y:=u)).symm.trans ho
  let g : Fin 16777215 → Kˣ := fun i=>u^i.val
  have hg : Function.Injective g := by
    intro i j hij
    have hh := pow_eq_pow_iff_modEq.mp (show u^i.val=u^j.val from hij)
    rw [hu] at hh
    exact Fin.ext (hh.eq_of_lt_of_lt i.isLt j.isLt)
  have hcard : Fintype.card (Fin 16777215)=Fintype.card Kˣ := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units, hc]
    norm_num
  have hsur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩).2
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    by_cases hx : x=0
    · exact ⟨0,(packed_value_zero z 24).trans hx.symm⟩
    · obtain ⟨i,hi⟩ := hsur (Units.mk0 x hx)
      have hpow : z^i.val=x := congrArg Units.val hi
      let word := packedPow 24 27 2 24 i.val
      refine ⟨⟨word % 2^24, Nat.mod_lt _ (by decide)⟩, ?_⟩
      change packedValue z 24 (word % 2^24)=x
      rw [packed_value_mod]
      have hh := packed_pow_sound z (CharTwo.add_self_eq_zero (1:K)) (by decide : 0<24)
        27 2 24 i.val (hz.trans (packed24_value_reduction z).symm)
        (i.isLt.trans (by decide : 16777215 < 2^24))
      exact (hh.trans (by rw [packed24_value_X, hpow]))
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]

end MathFleet.W23.A401119
