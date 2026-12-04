import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

/-!
Odd relative degree forces descent of normalized derivative fibers of cardinality
at most four. This obstruction is independent of the exponent or its weight.
Canonical problem oeis-a401119 is attributed to @max-otc.
-/

namespace MathFleet.W23.A401119

theorem odd_automorphism_four_slots_fixed {K : Type*} [Field K] [CharP K 2] [Finite K]
    (σ : K →+* K) (S : Set K) (hcard : S.ncard ≤ 4)
    (hpair : ∀ y ∈ S, y + 1 ∈ S) (hmap : ∀ y ∈ S, σ y ∈ S)
    {x : K} (hx : x ∈ S) {m : ℕ} (hm : Odd m)
    (hperiod : (σ : K → K)^[m] x = x) : σ x = x := by
  classical
  by_cases hfix : σ x = x
  · exact hfix
  have htwo : σ (σ x) = x ∨ σ (σ x) = x + 1 := by
    by_cases hshift : σ x = x + 1
    · left
      calc
        σ (σ x) = σ (x + 1) := congrArg σ hshift
        _ = (x + 1) + 1 := by rw [map_add, map_one, hshift]
        _ = x := CharTwo.add_cancel_right x 1
    have hneq (z : K) : z ≠ z + 1 := by
      intro h
      exact zero_ne_one (add_left_cancel ((add_zero z).trans h))
    have hcom : x ≠ σ x + 1 := by
      intro h
      apply hshift
      calc
        σ x = (σ x + 1) + 1 := (CharTwo.add_cancel_right (σ x) 1).symm
        _ = x + 1 := congrArg (fun y : K => y + 1) h.symm
    have hcard4 : ({x, x + 1, σ x, σ x + 1} : Set K).ncard = 4 := by
      have h0 : x ∉ ({x + 1, σ x, σ x + 1} : Set K) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hneq x, fun h => hfix h.symm, hcom⟩
      have h1 : x + 1 ∉ ({σ x, σ x + 1} : Set K) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hshift h.symm, fun h => hfix (add_right_cancel h).symm⟩
      rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
        Set.ncard_pair (hneq (σ x))]
    have hsub : ({x, x + 1, σ x, σ x + 1} : Set K) ⊆ S := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with h | h | h | h
      · rw [h]; exact hx
      · rw [h]; exact hpair x hx
      · rw [h]; exact hmap x hx
      · rw [h]; exact hpair (σ x) (hmap x hx)
    have hS : ({x, x + 1, σ x, σ x + 1} : Set K) = S :=
      Set.eq_of_subset_of_ncard_le hsub (hcard.trans hcard4.ge)
    have hret : σ (σ x) ∈ ({x, x + 1, σ x, σ x + 1} : Set K) := by
      rw [hS]
      exact hmap (σ x) (hmap x hx)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hret
    rcases hret with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hfix (σ.injective h))
    · apply False.elim
      apply hshift
      apply σ.injective
      simpa only [map_add, map_one] using h
  have hfour : Function.IsPeriodicPt (σ : K → K) 4 x := by
    change σ (σ (σ (σ x))) = x
    rcases htwo with h | h
    · exact (congrArg (fun z : K => σ (σ z)) h).trans h
    · calc
        σ (σ (σ (σ x))) = σ (σ (x + 1)) := congrArg (fun z : K => σ (σ z)) h
        _ = x := by rw [map_add, map_one, map_add, map_one, h, CharTwo.add_cancel_right]
  have hp : Function.IsPeriodicPt (σ : K → K) m x := hperiod
  have hcop : m.Coprime 4 := hm.coprime_two_right.mul_right hm.coprime_two_right
  have hg := hp.gcd hfour
  rw [show m.gcd 4 = 1 from hcop] at hg
  exact hg

theorem odd_relative_frobenius_iterate {K : Type*} [Field K] [CharP K 2]
    (e r : ℕ) (x : K) :
    ((iterateFrobenius K 2 e : K → K)^[r]) x = iterateFrobenius K 2 (e * r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Nat.mul_succ, iterateFrobenius_add_apply]

theorem odd_relative_derivative_descent {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (hdu : OMA.S_oeis_a401119.diffUnif n d ≤ 4)
    (b x : GaloisField 2 n) (hb : b ^ (2 ^ e) = b)
    (hx : (x + 1) ^ d + x ^ d = b) : x ^ (2 ^ e) = x := by
  classical
  let K := GaloisField 2 n
  let σ := iterateFrobenius K 2 e
  let S := differenceFiber d (1 : K) b
  have hcard : S.ncard ≤ 4 :=
    (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans hdu
  have hpair (y : K) (hy : y ∈ S) : y + 1 ∈ S := by
    change ((y + 1) + 1) ^ d + (y + 1) ^ d = b
    rw [CharTwo.add_cancel_right, add_comm]
    exact hy
  have hmap (y : K) (hy : y ∈ S) : σ y ∈ S := by
    change (σ y + 1) ^ d + (σ y) ^ d = b
    have hh := congrArg σ (show (y + 1) ^ d + y ^ d = b from hy)
    simp only [map_add, map_pow, map_one] at hh
    exact hh.trans (by simpa only [σ, iterateFrobenius_def] using hb)
  have hp : (σ : K → K)^[m] x = x := by
    let : Fintype K := Fintype.ofFinite _
    have hc : Fintype.card K = 2 ^ n := by
      simpa only [K, Nat.card_eq_fintype_card] using GaloisField.card 2 n hn
    change ((iterateFrobenius K 2 e : K → K)^[m]) x = x
    rw [odd_relative_frobenius_iterate, hnm, iterateFrobenius_def, ← hc]
    exact FiniteField.pow_card x
  have hf := odd_automorphism_four_slots_fixed σ S hcard hpair hmap
    (show x ∈ S from hx) hm hp
  simpa only [σ, iterateFrobenius_def] using hf

theorem diffUnif_gt_four_of_odd_descent_witness {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (b x : GaloisField 2 n)
    (hb : b ^ (2 ^ e) = b) (hx : (x + 1) ^ d + x ^ d = b)
    (hout : x ^ (2 ^ e) ≠ x) : 4 < OMA.S_oeis_a401119.diffUnif n d := by
  by_contra h
  exact hout (odd_relative_derivative_descent hn hnm hm (Nat.le_of_not_gt h) b x hb hx)

section

open OMA.S_oeis_a401119

theorem pow_from_witness_period {K : Type*} [Monoid K] {L d r j : ℕ}
    (x : K) (hL : x ^ L = 1) (h : Nat.ModEq L d (r * 2 ^ j)) :
    x ^ d = (x ^ r) ^ (2 ^ j) := by
  exact (pow_eq_pow_of_modEq h hL).trans (pow_mul x r (2 ^ j))

theorem odd_witness_period_exclusion {n t e m L d r j : ℕ} (ht : t ≠ 0)
    (hn : n ≠ 0) (htn : t ∣ n) (hdegree : e * m = t) (hm : Odd m)
    (x b : GaloisField 2 t) (hxL : x ^ L = 1) (hx1L : (x + 1) ^ L = 1)
    (hb : b ^ (2 ^ e) = b) (hder : (x + 1) ^ r + x ^ r = b)
    (hout : x ^ (2 ^ e) ≠ x) (h : Nat.ModEq L d (r * 2 ^ j)) :
    4 < diffUnif n d := by
  refine lt_of_lt_of_le ?_ (diffUnif_subfield_le ht hn htn d)
  apply diffUnif_gt_four_of_odd_descent_witness ht hdegree hm (b ^ (2 ^ j)) x
  · rw [← pow_mul, Nat.mul_comm (2 ^ j) (2 ^ e), pow_mul, hb]
  · rw [pow_from_witness_period (x + 1) hx1L h, pow_from_witness_period x hxL h,
      ← hder, add_pow_char_pow]
  · exact hout

theorem finite_set_witness_period_exclusion {n t L d r j w : ℕ} (ht : t ≠ 0)
    (hn : n ≠ 0) (htn : t ∣ n) (S : Set (GaloisField 2 t)) (b : GaloisField 2 t)
    (hsize : w ≤ S.ncard) (hperiod : ∀ x ∈ S, x ^ L = 1 ∧ (x + 1) ^ L = 1)
    (hder : ∀ x ∈ S, (x + 1) ^ r + x ^ r = b)
    (h : Nat.ModEq L d (r * 2 ^ j)) : w ≤ diffUnif n d := by
  have hsub : S ⊆ differenceFiber d 1 (b ^ (2 ^ j)) := by
    intro x hx
    change (x + 1) ^ d + x ^ d = b ^ (2 ^ j)
    rw [pow_from_witness_period (x + 1) (hperiod x hx).2 h,
        pow_from_witness_period x (hperiod x hx).1 h, ← hder x hx, add_pow_char_pow]
  exact ((hsize.trans (Set.ncard_le_ncard hsub)).trans
    (ncard_differenceFiber_le_diffUnif t d 1 (b ^ (2 ^ j)) one_ne_zero)).trans
      (diffUnif_subfield_le ht hn htn d)

end

theorem exists_phi25_root :
    ∃ z : GaloisField 2 20, z ^ 25 = 1 ∧ z ^ 20 + z ^ 15 + z ^ 10 + z ^ 5 + 1 = 0 := by
  obtain ⟨v, hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard
    (α := (GaloisField 2 20)ˣ)).mp inferInstance
  have hdiv : 25 ∣ orderOf v := by
    rw [hv, Nat.card_units, GaloisField.card 2 20 (by decide : (20 : ℕ) ≠ 0)]
    decide
  have hpos : orderOf v ≠ 0 := by rw [hv]; exact Nat.card_pos.ne'
  let u := v ^ (orderOf v / 25)
  have hu : orderOf u = 25 := orderOf_pow_orderOf_div hpos hdiv
  let z : GaloisField 2 20 := u
  have h25 : u ^ 25 = 1 := by rw [← hu, pow_orderOf_eq_one]
  have hz25 : z ^ 25 = 1 := by
    simpa only [z, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun y : (GaloisField 2 20)ˣ => (y : GaloisField 2 20)) h25
  have h5 : z ^ 5 ≠ 1 := by
    intro he
    have hunit : u ^ 5 = 1 := Units.ext (by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using he)
    have hd := orderOf_dvd_of_pow_eq_one hunit
    rw [hu] at hd
    norm_num at hd
  refine ⟨z, hz25, ?_⟩
  have h : (z ^ 5 - 1) * (z ^ 20 + z ^ 15 + z ^ 10 + z ^ 5 + 1) = 0 := by
    calc
      _ = z ^ 25 - 1 := by ring
      _ = 0 := by rw [hz25, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h5)

end MathFleet.W23.A401119
