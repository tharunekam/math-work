import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PairFiber
import Mathlib

namespace MathFleet.W23.A401119

open Polynomial OMA.S_oeis_a401119

theorem image_multiset_count_fiber {A K : Type*} [DecidableEq K] (s : Finset A)
    (F : A → K) (b : K) :
    (s.val.map F).count b = (s.filter (fun a => F a=b)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hb : F a=b
    · simp [ha,hb,Finset.filter_insert,ih]
    · simp [ha,hb,Ne.symm hb,Finset.filter_insert,ih]

theorem product_divides_field_square_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (v : Multiset K) :
    (v.map (fun a => X-C a)).prod ∣ (X^(Fintype.card K)-X : K[X])^2 ↔
      ∀ b : K, v.count b ≤ 2 := by
  classical
  have hp : (X^(Fintype.card K)-X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hp),
    Polynomial.roots_pow,FiniteField.roots_X_pow_card_sub_X,Multiset.le_iff_count]
  have hone (b : K) : (Finset.univ : Finset K).val.count b=1 :=
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ b)
  simp only [two_nsmul,Multiset.count_add,hone]

noncomputable def traceImageProduct (n d : ℕ) : (GaloisField 2 n)[X] := by
  classical
  let K := GaloisField 2 n
  let : Fintype K := Fintype.ofFinite K
  let S := Finset.univ.filter (fun u : K => Algebra.trace (ZMod 2) K u=0)
  exact ((S.val.map (fun u => dicksonPairValue u d)).map (fun a => X-C a)).prod

theorem diffUnif_le_four_iff_trace_product_dvd {n : ℕ} (hn : n≠0) (d : ℕ) :
    diffUnif n d ≤ 4 ↔ traceImageProduct n d ∣
      (X^(2^n)-X : (GaloisField 2 n)[X])^2 := by
  classical
  let K := GaloisField 2 n
  let : Fintype K := Fintype.ofFinite K
  let S := Finset.univ.filter (fun u : K => Algebra.trace (ZMod 2) K u=0)
  let F := fun u : K => dicksonPairValue u d
  have hcard : Fintype.card K = 2^n := by
    simpa only [K,Nat.card_eq_fintype_card] using GaloisField.card 2 n hn
  rw [diffUnif_le_four_iff_trace_polynomial_two hn]
  change _ ↔ ((S.val.map F).map (fun a => X-C a)).prod ∣ (X^(2^n)-X : K[X])^2
  rw [←hcard, product_divides_field_square_iff]
  apply forall_congr'
  intro b
  rw [image_multiset_count_fiber]
  have hset : ((S.filter (fun u => F u=b) : Finset K) : Set K) =
      {u : K | Algebra.trace (ZMod 2) K u=0 ∧ dicksonPairValue u d=b} := by
    ext u
    simp [S,F]
  rw [←hset,Set.ncard_coe_finset]

end MathFleet.W23.A401119
