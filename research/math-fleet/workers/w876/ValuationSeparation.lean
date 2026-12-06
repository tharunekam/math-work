import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Binary separation and the size of a block

Projecting to binary coordinates which distinguish every pair gives a cardinality
bound. For natural numbers, the coordinate indexed by the 2-adic valuation of a
positive difference distinguishes its two endpoints.
-/

open scoped BigOperators

namespace SidonPacking

/-- Projection onto the marked coordinates is injective on the block. -/
theorem card_le_two_pow_of_separating_bits {α β : Type*} (A : Finset α)
    (S : Finset β) (bit : α → β → Bool)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i ∈ S, bit x i ≠ bit y i) :
    A.card ≤ 2 ^ S.card := by
  classical
  let code : A → (S → Bool) := fun x i => bit x.val i.val
  have hinj : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    by_contra hxy
    obtain ⟨i, hi, hne⟩ := h x x.property y y.property hxy
    exact hne (congrFun he ⟨i, hi⟩)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code hinj

/-- It suffices to mark the least coordinate on which two natural numbers differ. -/
theorem card_le_two_pow_of_first_difference (A S : Finset ℕ)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ i : ℕ, x.testBit i ≠ y.testBit i →
      (∀ j < i, x.testBit j = y.testBit j) → i ∈ S) :
    A.card ≤ 2 ^ S.card := by
  classical
  apply card_le_two_pow_of_separating_bits A S Nat.testBit
  intro x hx y hy hxy
  have hex : ∃ i, x.testBit i ≠ y.testBit i := by
    by_contra! hall
    exact hxy (Nat.eq_of_testBit_eq hall)
  have hdiff := Nat.find_spec hex
  have hearlier : ∀ j < Nat.find hex, x.testBit j = y.testBit j := by
    intro j hj
    by_contra hn
    exact Nat.find_min hex hj hn
  exact ⟨Nat.find hex, h x hx y hy _ hdiff hearlier, hdiff⟩

/-- Numbers differing by an odd multiple of `2 ^ i` differ at bit `i`. -/
theorem testBit_ne_of_exact_pow_dvd {x y i : ℕ} (hxy : x ≤ y)
    (hd : 2 ^ i ∣ y - x) (hs : ¬ 2 ^ (i + 1) ∣ y - x) :
    x.testBit i ≠ y.testBit i := by
  have hlo : x % 2 ^ i = y % 2 ^ i := (Nat.modEq_iff_dvd' hxy).2 hd
  intro heq
  apply hs
  apply (Nat.modEq_iff_dvd' hxy).1
  change x % 2 ^ (i + 1) = y % 2 ^ (i + 1)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hlt : j < i
  · have hbit := congrArg (fun n : ℕ => n.testBit j) hlo
    have hsmall : x.testBit j = y.testBit j := by
      simpa [Nat.testBit_mod_two_pow, hlt] using hbit
    simp [Nat.testBit_mod_two_pow, Nat.lt_succ_of_lt hlt, hsmall]
  · by_cases hji : j = i
    · subst j
      simp [Nat.testBit_mod_two_pow, heq]
    · have hlarge : ¬ j < i + 1 := by omega
      simp [Nat.testBit_mod_two_pow, hlarge]

/-- Actual 2-adic valuations of the positive differences give separating coordinates. -/
theorem card_le_two_pow_of_difference_valuations (A S : Finset ℕ)
    (h : ∀ x ∈ A, ∀ y ∈ A, x < y → padicValNat 2 (y - x) ∈ S) :
    A.card ≤ 2 ^ S.card := by
  have ordered (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
      ∃ i ∈ S, x.testBit i ≠ y.testBit i := by
    let i := padicValNat 2 (y - x)
    have hn : y - x ≠ 0 := by omega
    refine ⟨i, h x hx y hy hxy, testBit_ne_of_exact_pow_dvd hxy.le ?_ ?_⟩
    · exact (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hn).2 le_rfl
    · rw [padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hn]
      exact Nat.not_succ_le_self _
  apply card_le_two_pow_of_separating_bits A S Nat.testBit
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ordered x y hx hy hlt
  · obtain ⟨i, hi, hne⟩ := ordered y x hy hx hgt
    exact ⟨i, hi, Ne.symm hne⟩

/-- For disjoint spectra, every marked coordinate contributes to just one block. -/
theorem prod_card_le_two_pow_of_disjoint_bits {ι α β : Type*} [DecidableEq β]
    (J : Finset ι) (U : Finset β) (A : ι → Finset α) (S : ι → Finset β)
    (hcard : ∀ j ∈ J, (A j).card ≤ 2 ^ (S j).card)
    (hsub : ∀ j ∈ J, S j ⊆ U) (hdis : (J : Set ι).PairwiseDisjoint S) :
    (∏ j ∈ J, (A j).card) ≤ 2 ^ U.card := by
  classical
  have hbound : (J.biUnion S).card ≤ U.card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
    exact hsub j hj hij
  calc
    (∏ j ∈ J, (A j).card) ≤ ∏ j ∈ J, 2 ^ (S j).card := Finset.prod_le_prod' hcard
    _ = 2 ^ (∑ j ∈ J, (S j).card) := Finset.prod_pow_eq_pow_sum J _ 2
    _ ≤ 2 ^ U.card := Nat.pow_le_pow_right (by decide) (by rwa [← Finset.card_biUnion hdis])

end SidonPacking
