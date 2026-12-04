import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.DicksonPair
import FleetResearch.W23.A401119.AbsoluteArtinSchreier
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem pair_center_fiber_twice {K : Type*} [Field K] [Finite K] [CharP K 2]
    (d : ℕ) (b : K) :
    Set.ncard {x : K | (x+1)^d+x^d=b} =
      2 * Set.ncard {u : K | (∃ x : K, pairCenter x=u) ∧ dicksonPairValue u d=b} := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let C := Finset.univ.filter (fun x : K => (x+1)^d+x^d=b)
  let U := C.image pairCenter
  have hC : (C : Set K) = {x : K | (x+1)^d+x^d=b} := by ext x; simp [C]
  have hU : (U : Set K) = {u : K | (∃ x : K, pairCenter x=u) ∧ dicksonPairValue u d=b} := by
    ext u
    constructor
    · intro hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      refine ⟨⟨x,rfl⟩,?_⟩
      rw [dickson_pair_eval]
      exact (Finset.mem_filter.mp hx).2
    · rintro ⟨⟨x,rfl⟩, hx⟩
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(dickson_pair_eval x d).symm.trans hx⟩,rfl⟩
  have hmaps : ∀ x ∈ C, pairCenter x ∈ U := fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hcount : ∀ u ∈ U, (C.filter (fun x => pairCenter x=u)).card=2 := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    have hx1 : x+1 ∈ C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [CharTwo.add_cancel_right,add_comm]
      exact (Finset.mem_filter.mp hx).2
    have hset : C.filter (fun y => pairCenter y=pairCenter x) = {x,x+1} := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,pair_center_eq_iff]
      constructor
      · exact And.right
      · intro hy
        refine ⟨?_,hy⟩
        rcases hy with rfl | rfl
        · exact hx
        · exact hx1
    have hne : x≠x+1 := by
      intro h
      exact zero_ne_one (add_left_cancel (show x+0=x+1 by simpa only [add_zero] using h))
    rw [hset,Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hne),
      Finset.card_singleton]
  rw [← hC,← hU,Set.ncard_coe_finset,Set.ncard_coe_finset]
  calc
    C.card = ∑ u ∈ U, (C.filter (fun x => pairCenter x=u)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _u ∈ U, 2 := Finset.sum_congr rfl hcount
    _ = 2*U.card := by simp [Nat.mul_comm]

theorem normalized_trace_polynomial_fiber {n : ℕ} (hn : n≠0) (d : ℕ) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x+1)^d+x^d=b} =
      2*Set.ncard {u : GaloisField 2 n |
        Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 ∧ dicksonPairValue u d=b} := by
  rw [pair_center_fiber_twice]
  congr 2
  ext u
  change ((∃ x : GaloisField 2 n, x^2+x=u) ∧ dicksonPairValue u d=b) ↔ _
  rw [galoisField_artinSchreier_iff_algebraTrace hn]
  rfl

theorem diffUnif_le_four_iff_trace_polynomial_two {n : ℕ} (hn : n≠0) (d : ℕ) :
    diffUnif n d≤4 ↔ ∀ b : GaloisField 2 n,
      Set.ncard {u : GaloisField 2 n | Algebra.trace (ZMod 2) (GaloisField 2 n) u=0 ∧
        dicksonPairValue u d=b} ≤ 2 := by
  constructor
  · intro h b
    have hh := (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans h
    change Set.ncard {x : GaloisField 2 n | (x+1)^d+x^d=b} ≤ 4 at hh
    rw [normalized_trace_polynomial_fiber hn] at hh
    omega
  · intro h
    rw [diffUnif_eq_normalized]
    apply csSup_le
    · exact ⟨_,0,rfl⟩
    · rintro k ⟨b,rfl⟩
      rw [normalized_trace_polynomial_fiber hn]
      have hh := h b
      omega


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

theorem product_divides_field_square_iff {K : Type*} [Field K] [Fintype K]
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
