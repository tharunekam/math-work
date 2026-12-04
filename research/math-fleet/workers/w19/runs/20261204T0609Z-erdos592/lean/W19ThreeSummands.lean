/-
SPDX-License-Identifier: Apache-2.0

Exact meaning of the three-term CNF frontier for Erdős 592.
The imported indecCount definition is the attributed Jared Wilder framework
ported in W19OrdinalFrontier. The expansion and equivalence proofs here use
Mathlib's canonical CNF theorems and contain no partition-relation hypotheses.
-/

import W19OrdinalFrontier
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Pairwise

namespace W19ThreeSummands

open Cardinal Ordinal W19OrdinalFrontier

universe u

/-- Repeat each CNF exponent according to its finite coefficient. -/
noncomputable def expandedExponents (γ : Ordinal.{u}) : List Ordinal.{u} :=
  (CNF ω γ).flatMap fun p => List.replicate p.2.card.toNat p.1

theorem expandedExponents_length (γ : Ordinal.{u}) :
    (expandedExponents γ).length = indecCount γ := by
  simp [expandedExponents, indecCount]

private theorem finite_coefficient_eq_nat {c : Ordinal.{u}} (hc : c < ω) :
    ((c.card.toNat : ℕ) : Ordinal.{u}) = c := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hc
  simp

private theorem expanded_sum (l : List (Ordinal.{u} × Ordinal.{u}))
    (hcoeff : ∀ p ∈ l, p.2 < ω) :
    ((l.flatMap fun p => List.replicate p.2.card.toNat p.1).map
      (fun e => (ω : Ordinal.{u}) ^ e)).sum =
      l.foldr (fun p r => ω ^ p.1 * p.2 + r) 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := finite_coefficient_eq_nat (hcoeff p (by simp))
    have ht := ih (fun q hq => hcoeff q (by simp [hq]))
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, Ordinal.nsmul_eq_mul, List.foldr_cons]
    rw [hp, ht]

/-- Expanding the finite coefficients does not change the represented ordinal. -/
theorem expandedExponents_sum (γ : Ordinal.{u}) :
    ((expandedExponents γ).map (fun e => (ω : Ordinal.{u}) ^ e)).sum = γ := by
  exact (expanded_sum (CNF ω γ) (fun _ hp => CNF.snd_lt one_lt_omega0 hp)).trans
    (CNF.foldr ω γ)

/-- Repetition turns the strictly decreasing CNF exponents into a
nonincreasing list, including all coefficient multiplicities. -/
theorem expandedExponents_sorted (γ : Ordinal.{u}) :
    (expandedExponents γ).Pairwise (· ≥ ·) := by
  unfold expandedExponents
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p _
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · have hs : (CNF ω γ).Pairwise (fun p q => q.1 ≤ p.1) :=
      List.pairwise_map.mp (CNF.sortedGT ω γ).sortedGE.pairwise
    apply hs.imp
    intro p q hpq x hx y hy
    have hx' : x = p.1 := (List.mem_replicate.mp hx).2
    have hy' : y = q.1 := (List.mem_replicate.mp hy).2
    simpa only [hx', hy'] using hpq

/-- Exactly three counted CNF terms give three ordered powers of omega. -/
theorem three_summands_of_indecCount {γ : Ordinal.{u}}
    (hγ : indecCount γ = 3) :
    ∃ a b c : Ordinal.{u}, b ≤ a ∧ c ≤ b ∧ γ = ω ^ a + ω ^ b + ω ^ c := by
  have hlen : (expandedExponents γ).length = 3 := by
    rw [expandedExponents_length, hγ]
  obtain ⟨a, b, c, hl⟩ := List.length_eq_three.mp hlen
  have hs := expandedExponents_sorted γ
  rw [hl] at hs
  have hba : b ≤ a := (List.pairwise_cons.mp hs).1 b (by simp)
  have hcb : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
  have hv := expandedExponents_sum γ
  rw [hl] at hv
  exact ⟨a, b, c, hba, hcb, by simpa [add_assoc] using hv.symm⟩

/-- Adding a lower tail to a nonzero finite CNF coefficient exposes that
coefficient as an exact contribution to indecCount. -/
theorem indecCount_opow_mul_add (a : Ordinal.{u}) (n : ℕ) (hn : n ≠ 0)
    (δ : Ordinal.{u}) (hδ : δ < ω ^ a) :
    indecCount (ω ^ a * (n : Ordinal.{u}) + δ) = n + indecCount δ := by
  have hn' : (n : Ordinal.{u}) ≠ 0 := by exact_mod_cast hn
  rw [indecCount, CNF.opow_mul_add one_lt_omega0 hn' (natCast_lt_omega0 n) hδ]
  simp [indecCount]

theorem indecCount_opow_mul (a : Ordinal.{u}) (n : ℕ) (hn : n ≠ 0) :
    indecCount (ω ^ a * (n : Ordinal.{u})) = n := by
  simpa using indecCount_opow_mul_add a n hn 0 (Ordinal.opow_pos a omega0_pos)

theorem indecCount_omega_power (a : Ordinal.{u}) : indecCount (ω ^ a) = 1 := by
  simpa using indecCount_opow_mul a 1 (by decide)

/-- Equal adjacent exponents contribute their multiplicity; unequal sorted
exponents give distinct CNF entries. -/
theorem indecCount_two_powers {a b : Ordinal.{u}} (hba : b ≤ a) :
    indecCount (ω ^ a + ω ^ b) = 2 := by
  by_cases he : b = a
  · subst b
    simpa [Ordinal.mul_two] using indecCount_opow_mul a 2 (by decide)
  · have hlt : (ω : Ordinal.{u}) ^ b < ω ^ a :=
      (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (lt_of_le_of_ne hba he)
    simpa [indecCount_omega_power] using indecCount_opow_mul_add a 1 (by decide) (ω ^ b) hlt

private theorem ordinal_mul_three (x : Ordinal.{u}) : x * 3 = x + x + x := by
  have hthree : (3 : Ordinal.{u}) = (2 : Ordinal.{u}) + 1 := by
    exact_mod_cast (show (3 : ℕ) = 2 + 1 from rfl)
  rw [hthree, mul_add_one, Ordinal.mul_two]

/-- A nonincreasing sum of three omega powers has exactly three expanded
CNF terms. The ordering prevents ordinal absorption of an earlier term. -/
theorem indecCount_three_powers {a b c : Ordinal.{u}} (hba : b ≤ a) (hcb : c ≤ b) :
    indecCount (ω ^ a + ω ^ b + ω ^ c) = 3 := by
  by_cases he : b = a
  · subst b
    by_cases hc : c = a
    · subst c
      simpa [ordinal_mul_three] using indecCount_opow_mul a 3 (by decide)
    · have hlt : (ω : Ordinal.{u}) ^ c < ω ^ a :=
        (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (lt_of_le_of_ne hcb hc)
      simpa [Ordinal.mul_two, indecCount_omega_power] using
        indecCount_opow_mul_add a 2 (by decide) (ω ^ c) hlt
  · have hba' : b < a := lt_of_le_of_ne hba he
    have hb : (ω : Ordinal.{u}) ^ b < ω ^ a :=
      (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr hba'
    have hc : (ω : Ordinal.{u}) ^ c < ω ^ a :=
      (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (hcb.trans_lt hba')
    have htail : (ω : Ordinal.{u}) ^ b + ω ^ c < ω ^ a :=
      (isPrincipal_add_omega0_opow a) hb hc
    have hcount := indecCount_two_powers hcb
    rw [add_assoc]
    simpa [hcount] using indecCount_opow_mul_add a 1 (by decide) (ω ^ b + ω ^ c) htail

/-- Exact bridge between the coefficient-count definition and the literal
three-indecomposable-summand form, in every ordinal universe. -/
theorem indecCount_eq_three_iff (γ : Ordinal.{u}) :
    indecCount γ = 3 ↔
      ∃ a b c : Ordinal.{u}, b ≤ a ∧ c ≤ b ∧ γ = ω ^ a + ω ^ b + ω ^ c := by
  constructor
  · exact three_summands_of_indecCount
  · rintro ⟨a, b, c, hba, hcb, rfl⟩
    exact indecCount_three_powers hba hcb

/-- The five-class framework's frontier is exactly the three-summand form.
This is an ordinal-shape statement, with no Ramsey conclusion. -/
theorem ClassD_iff_three_summands (β : Ordinal.{u}) :
    ClassD β ↔ ∃ a b c : Ordinal.{u}, b ≤ a ∧ c ≤ b ∧
      β = ω ^ (ω ^ a + ω ^ b + ω ^ c) := by
  constructor
  · rintro ⟨_, γ, hβ, hc⟩
    obtain ⟨a, b, c, hba, hcb, hγ⟩ := three_summands_of_indecCount hc
    exact ⟨a, b, c, hba, hcb, by simpa [hγ] using hβ⟩
  · rintro ⟨a, b, c, hba, hcb, rfl⟩
    have hc := indecCount_three_powers hba hcb
    have hn : (ω : Ordinal.{u}) ^ a + ω ^ b + ω ^ c ≠ 0 := by
      intro hzero
      rw [hzero, indecCount_zero] at hc
      omega
    exact ⟨three_le_omega0_opow hn, _, rfl, hc⟩

/-- For a countable ordinal, all three exponents in the sorted decomposition
are countable. The arithmetic decomposition itself needed no countability. -/
theorem countable_three_summands {γ : Ordinal.{u}}
    (hγ : γ.card ≤ ℵ₀) (hc : indecCount γ = 3) :
    ∃ a b c : Ordinal.{u}, a.card ≤ ℵ₀ ∧ b.card ≤ ℵ₀ ∧ c.card ≤ ℵ₀ ∧
      b ≤ a ∧ c ≤ b ∧ γ = ω ^ a + ω ^ b + ω ^ c := by
  obtain ⟨a, b, c, hba, hcb, he⟩ := three_summands_of_indecCount hc
  have hle : (ω : Ordinal.{u}) ^ a ≤ ω ^ a + ω ^ b + ω ^ c :=
    (le_self_add : (ω : Ordinal.{u}) ^ a ≤ ω ^ a + ω ^ b).trans le_self_add
  have ha : a.card ≤ ℵ₀ := (countable_omega_power_iff a).mp
    ((Ordinal.card_le_card hle).trans (by simpa only [← he] using hγ))
  have hb : b.card ≤ ℵ₀ := (Ordinal.card_le_card hba).trans ha
  have hc' : c.card ≤ ℵ₀ := (Ordinal.card_le_card hcb).trans hb
  exact ⟨a, b, c, ha, hb, hc', hba, hcb, he⟩

/-- Countable-domain version matching the registered Erdős 592 scope. -/
theorem countable_ClassD_iff_three_summands (β : Ordinal.{u}) (hβ : β.card ≤ ℵ₀) :
    ClassD β ↔ ∃ a b c : Ordinal.{u}, a.card ≤ ℵ₀ ∧ b.card ≤ ℵ₀ ∧ c.card ≤ ℵ₀ ∧
      b ≤ a ∧ c ≤ b ∧ β = ω ^ (ω ^ a + ω ^ b + ω ^ c) := by
  constructor
  · intro hD
    obtain ⟨γ, hγ, he, hc⟩ := countable_ClassD_witness hβ hD
    obtain ⟨a, b, c, ha, hb, hc', hba, hcb, hsum⟩ := countable_three_summands hγ hc
    exact ⟨a, b, c, ha, hb, hc', hba, hcb, by simpa [hsum] using he⟩
  · rintro ⟨a, b, c, _, _, _, hba, hcb, he⟩
    exact (ClassD_iff_three_summands β).mpr ⟨a, b, c, hba, hcb, he⟩

end W19ThreeSummands
