import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.OddDescent
import Mathlib

/-! Unconditional two-step period of the pair center and four-step period
of the point in any derivative fiber of size at most four. No restriction
on the relative extension degree is needed. Canonical problem: @max-otc. -/

namespace MathFleet.W23.A401119

theorem four_slots_pair_after_two {K : Type*} [Field K] [CharP K 2] [Finite K]
    (σ : K →+* K) (S : Set K) (hcard : S.ncard ≤ 4)
    (hpair : ∀ y ∈ S, y + 1 ∈ S) (hmap : ∀ y ∈ S, σ y ∈ S)
    {x : K} (hx : x ∈ S) : σ (σ x) = x ∨ σ (σ x) = x + 1 := by
  classical
  by_cases hfix : σ x = x
  · exact Or.inl ((congrArg σ hfix).trans hfix)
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

theorem four_slots_coordinate_period {K : Type*} [Field K] [CharP K 2]
    (σ : K →+* K) (x : K) (htwo : σ (σ x) = x ∨ σ (σ x) = x + 1) :
    σ (σ (σ (σ x))) = x := by
  rcases htwo with h | h
  · exact (congrArg (fun z : K => σ (σ z)) h).trans h
  · calc
      σ (σ (σ (σ x))) = σ (σ (x + 1)) := congrArg (fun z : K => σ (σ z)) h
      _ = x := by rw [map_add, map_one, map_add, map_one, h, CharTwo.add_cancel_right]

theorem four_slots_center_period {K : Type*} [Field K] [CharP K 2]
    (σ : K →+* K) (x : K) (htwo : σ (σ x) = x ∨ σ (σ x) = x + 1) :
    σ (σ (x ^ 2 + x)) = x ^ 2 + x := by
  simp only [map_add, map_pow]
  rcases htwo with h | h
  · rw [h]
  · rw [h]
    calc
      (x + 1) ^ 2 + (x + 1) = x ^ 2 + x + (x + x) + (1 + 1) := by ring
      _ = x ^ 2 + x := by simp only [CharTwo.add_self_eq_zero, add_zero]

theorem normalized_relative_periods {n e d : ℕ}
    (hdu : OMA.S_oeis_a401119.diffUnif n d ≤ 4)
    (b x : GaloisField 2 n) (hb : b ^ (2 ^ e) = b)
    (hx : (x + 1) ^ d + x ^ d = b) :
    x ^ (2 ^ (e * 4)) = x ∧ (x ^ 2 + x) ^ (2 ^ (e * 2)) = x ^ 2 + x := by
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
  have ht := four_slots_pair_after_two σ S hcard hpair hmap (show x ∈ S from hx)
  have h4 : ((iterateFrobenius K 2 e : K → K)^[4]) x = x :=
    four_slots_coordinate_period σ x ht
  have h2 : ((iterateFrobenius K 2 e : K → K)^[2]) (x ^ 2 + x) = x ^ 2 + x :=
    four_slots_center_period σ x ht
  constructor
  · simpa only [odd_relative_frobenius_iterate, iterateFrobenius_def] using h4
  · simpa only [odd_relative_frobenius_iterate, iterateFrobenius_def] using h2

theorem diffUnif_gt_four_of_relative_period_witness {n e d : ℕ}
    (b x : GaloisField 2 n) (hb : b ^ (2 ^ e) = b)
    (hx : (x + 1) ^ d + x ^ d = b)
    (hbad : x ^ (2 ^ (e * 4)) ≠ x ∨ (x ^ 2 + x) ^ (2 ^ (e * 2)) ≠ x ^ 2 + x) :
    4 < OMA.S_oeis_a401119.diffUnif n d := by
  by_contra h
  have hgood := normalized_relative_periods (Nat.le_of_not_gt h) b x hb hx
  exact hbad.elim (fun hn => hn hgood.1) (fun hn => hn hgood.2)

end MathFleet.W23.A401119
