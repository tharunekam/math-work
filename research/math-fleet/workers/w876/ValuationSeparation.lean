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

/-- The finite set of 2-adic valuations attained by positive differences in `A`. -/
def differenceSpectrum (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun x => (A.filter (fun y => x < y)).image (fun y => padicValNat 2 (y - x))

/-- Every finite set of naturals injects into the bits indexed by its difference spectrum. -/
theorem card_le_two_pow_differenceSpectrum (A : Finset ℕ) :
    A.card ≤ 2 ^ (differenceSpectrum A).card := by
  apply card_le_two_pow_of_difference_valuations
  intro x hx y hy hxy
  exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y,
    Finset.mem_filter.mpr ⟨hy, hxy⟩, rfl⟩⟩

/-- A block of diameter less than `2 ^ m` uses only the `m` lowest valuations. -/
theorem differenceSpectrum_subset_range (A : Finset ℕ) (m : ℕ)
    (hwidth : ∀ x ∈ A, ∀ y ∈ A, x < y → y - x < 2 ^ m) :
    differenceSpectrum A ⊆ Finset.range m := by
  intro i hi
  obtain ⟨x, hx, himg⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp himg
  obtain ⟨hyA, hxy⟩ := Finset.mem_filter.mp hy
  have hp : 0 < y - x := Nat.sub_pos_of_lt hxy
  have hd : 2 ^ padicValNat 2 (y - x) ∣ y - x :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1) hp.ne').2 le_rfl
  apply Finset.mem_range.mpr
  by_contra! hle
  exact (not_le_of_gt (hwidth x hx y hyA hxy))
    ((Nat.pow_le_pow_right Nat.zero_lt_two hle).trans (Nat.le_of_dvd hp hd))

private theorem sum_mem_indicator {κ : Type*} (u : Finset κ) (p : κ → Prop)
    [DecidablePred p] : (∑ i ∈ u, if p i then (1 : ℕ) else 0) = (u.filter p).card := by
  rw [← Finset.sum_filter (s := u) p (fun _ => (1 : ℕ))]
  simp

/-- Double count the incidences `(j,i)` with `j ∈ J` and `i ∈ S j`.
Different blocks may have identical spectra. -/
theorem sum_card_le_of_bounded_bit_multiplicity {ι β : Type*} [DecidableEq β]
    (J : Finset ι) (U : Finset β) (S : ι → Finset β) (L : ℕ)
    (hsub : ∀ j ∈ J, S j ⊆ U)
    (hcap : ∀ i ∈ U, (J.filter (fun j => i ∈ S j)).card ≤ L) :
    (∑ j ∈ J, (S j).card) ≤ L * U.card := by
  classical
  have row (j : ι) (hj : j ∈ J) :
      (S j).card = ∑ i ∈ U, if i ∈ S j then (1 : ℕ) else 0 := by
    rw [sum_mem_indicator]
    have he : U.filter (fun i => i ∈ S j) = S j := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨hsub j hj hi, hi⟩⟩
    rw [he]
  calc
    (∑ j ∈ J, (S j).card) = ∑ j ∈ J, ∑ i ∈ U, if i ∈ S j then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl row
    _ = ∑ i ∈ U, ∑ j ∈ J, if i ∈ S j then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ U, L := by
      apply Finset.sum_le_sum
      intro i hi
      rw [sum_mem_indicator]
      exact hcap i hi
    _ = L * U.card := by simp [Nat.mul_comm]

/-- Product bound for natural-number blocks whose valuations each occur at most `L` times. -/
theorem prod_card_le_two_pow_of_valuation_budget {ι : Type*} (J : Finset ι)
    (A : ι → Finset ℕ) (m L : ℕ)
    (hwidth : ∀ j ∈ J, ∀ x ∈ A j, ∀ y ∈ A j, x < y → y - x < 2 ^ m)
    (hcap : ∀ t < m, (J.filter (fun j => t ∈ differenceSpectrum (A j))).card ≤ L) :
    (∏ j ∈ J, (A j).card) ≤ 2 ^ (L * m) := by
  have hsum := sum_card_le_of_bounded_bit_multiplicity J (Finset.range m)
    (fun j => differenceSpectrum (A j)) L
    (fun j hj => differenceSpectrum_subset_range (A j) m (hwidth j hj))
    (fun t ht => hcap t (Finset.mem_range.mp ht))
  calc
    (∏ j ∈ J, (A j).card) ≤ ∏ j ∈ J, 2 ^ (differenceSpectrum (A j)).card :=
      Finset.prod_le_prod' (fun j _ => card_le_two_pow_differenceSpectrum (A j))
    _ = 2 ^ (∑ j ∈ J, (differenceSpectrum (A j)).card) := Finset.prod_pow_eq_pow_sum J _ 2
    _ ≤ 2 ^ (L * m) := Nat.pow_le_pow_right (by decide) (by simpa using hsum)

end SidonPacking
