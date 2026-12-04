import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NegativePowerField
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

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
