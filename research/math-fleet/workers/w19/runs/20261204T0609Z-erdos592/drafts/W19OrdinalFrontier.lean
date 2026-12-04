/-
SPDX-License-Identifier: Apache-2.0

Ordinal classification framework adapted from Jared Wilder,
https://github.com/jaredwilder/erdos592-ordinal-ramsey
commit d1674a0184cb8fa51f050a6e90c51ec3c6bff0aa,
research/Erdos592Frontier.lean and research/Erdos592Reduction.lean.

The original Apache-2.0 license and exact Git-blob provenance are retained in
research592/source-scout/jaredwilder-reference/.

Changes in this module: a distinct namespace, use of the canonical registered
Ramsey predicate, explicit countability on all conditional literature inputs,
and countability transport for omega powers. The ordinal partition and
instance proofs below are adapted from Wilder. No literature verdict is
introduced as an axiom or asserted without a proof hypothesis.
-/

import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.ToNat
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace W19OrdinalFrontier

open Cardinal Ordinal Set

universe u

/-! These five classes describe ordinal shapes. Membership in a class alone
does not prove any positive or negative Ramsey verdict. -/

private lemma zero_lt_three : (0 : Ordinal.{u}) < 3 := by
  have h : ((0 : ℕ) : Ordinal.{u}) < ((3 : ℕ) : Ordinal.{u}) := by
    exact_mod_cast (by omega : (0 : ℕ) < 3)
  simpa using h

private lemma zero_lt_two : (0 : Ordinal.{u}) < 2 := by
  have h : ((0 : ℕ) : Ordinal.{u}) < ((2 : ℕ) : Ordinal.{u}) := by
    exact_mod_cast (by omega : (0 : ℕ) < 2)
  simpa using h

private lemma zero_lt_four : (0 : Ordinal.{u}) < 4 := by
  have h : ((0 : ℕ) : Ordinal.{u}) < ((4 : ℕ) : Ordinal.{u}) := by
    exact_mod_cast (by omega : (0 : ℕ) < 4)
  simpa using h

private lemma one_lt_three : (1 : Ordinal.{u}) < 3 := by
  have h : ((1 : ℕ) : Ordinal.{u}) < ((3 : ℕ) : Ordinal.{u}) := by
    exact_mod_cast (by omega : (1 : ℕ) < 3)
  simpa using h

private lemma two_lt_three : (2 : Ordinal.{u}) < 3 := by
  have h : ((2 : ℕ) : Ordinal.{u}) < ((3 : ℕ) : Ordinal.{u}) := by
    exact_mod_cast (by omega : (2 : ℕ) < 3)
  simpa using h

private lemma three_lt_omega0 : (3 : Ordinal.{u}) < ω := by
  simpa using Ordinal.natCast_lt_omega0 3

private lemma two_lt_omega0 : (2 : Ordinal.{u}) < ω := by
  simpa using Ordinal.natCast_lt_omega0 2

private lemma four_lt_omega0 : (4 : Ordinal.{u}) < ω := by
  simpa using Ordinal.natCast_lt_omega0 4

private lemma three_ne_zero : (3 : Ordinal.{u}) ≠ 0 := ne_of_gt zero_lt_three
private lemma two_ne_zero' : (2 : Ordinal.{u}) ≠ 0 := ne_of_gt zero_lt_two
private lemma four_ne_zero : (4 : Ordinal.{u}) ≠ 0 := ne_of_gt zero_lt_four

/-- `3 ≤ ω^γ` whenever `γ ≠ 0`; used to place every `ω^γ` (γ ≠ 0) above Specker's cut-off. -/
theorem three_le_omega0_opow {γ : Ordinal.{u}} (hγ : γ ≠ 0) : (3 : Ordinal.{u}) ≤ ω ^ γ := by
  have h1 : (1 : Ordinal.{u}) ≤ γ := Order.one_le_iff_ne_zero.2 hγ
  have hle : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) ≤ ω ^ γ :=
    Ordinal.opow_le_opow_right omega0_pos h1
  rw [opow_one] at hle
  exact le_of_lt (lt_of_lt_of_le three_lt_omega0 hle)

/-! ## 4. Counting indecomposable summands

Every ordinal is uniquely a decreasing finite sum of additively indecomposable ordinals; that
decomposition is exactly the Cantor normal form with each coefficient `c` read as `c` repeats of
`ω^e`. So the number of indecomposable summands of `γ` is the sum of the base-`ω` CNF
coefficients. Taking this as the DEFINITION makes the count a function, hence automatically
well-defined — no uniqueness theorem is needed to make the classification exclusive. -/

/-- The number of additively indecomposable summands of `γ`: the sum of the coefficients of the
base-`ω` Cantor normal form of `γ`. `indecCount 0 = 0`, `indecCount 3 = 3` (`3 = 1 + 1 + 1`),
`indecCount ω = 1`, `indecCount (ω + 1) = 2`. -/
noncomputable def indecCount (γ : Ordinal.{u}) : ℕ :=
  ((CNF ω γ).map fun p => p.2.card.toNat).sum

@[simp] theorem indecCount_zero : indecCount (0 : Ordinal.{u}) = 0 := by
  simp [indecCount]

/-- For a nonzero finite ordinal the CNF is the single term `(0, γ)`, so the count is `γ`. -/
theorem indecCount_of_lt_omega0 {γ : Ordinal.{u}} (h0 : γ ≠ 0) (h : γ < ω) :
    indecCount γ = γ.card.toNat := by
  rw [indecCount, Ordinal.CNF.of_lt h0 h]
  simp

theorem indecCount_one : indecCount (1 : Ordinal.{u}) = 1 := by
  rw [indecCount_of_lt_omega0 one_ne_zero (by simpa using Ordinal.natCast_lt_omega0 1)]
  simp

theorem indecCount_two : indecCount (2 : Ordinal.{u}) = 2 := by
  rw [indecCount_of_lt_omega0 two_ne_zero' two_lt_omega0]
  simp

/-- `3 = 1 + 1 + 1` is a sum of exactly three indecomposables. This is the fact that makes
`β = ω^3` the smallest open instance of Erdős 592. -/
theorem indecCount_three : indecCount (3 : Ordinal.{u}) = 3 := by
  rw [indecCount_of_lt_omega0 three_ne_zero three_lt_omega0]
  simp

theorem indecCount_four : indecCount (4 : Ordinal.{u}) = 4 := by
  rw [indecCount_of_lt_omega0 four_ne_zero four_lt_omega0]
  simp

/-! ## 5. The five classes

The classification is on `β` (the exponent in `α = ω^β`), exactly as Erdős 592 asks. -/

/-- **Class A** — `β < 3`. Literature verdict: TRUE (β = 0 trivially — see `P_zero`; β = 1 is
Ramsey's theorem; β = 2 is Specker [Sp57]). -/
def ClassA (β : Ordinal.{u}) : Prop := β < 3

/-- **Class B** — `β ≥ 3` and `β` is not additively indecomposable.
Literature verdict: FALSE (Galvin–Larson [GaLa74]; contains Specker's `3 ≤ β < ω`). -/
def ClassB (β : Ordinal.{u}) : Prop := 3 ≤ β ∧ ¬ IsPrincipal (· + ·) β

/-- **Class C** — `β = ω^γ ≥ 3` with `γ` a sum of one or two indecomposables.
Literature verdict: TRUE (Schipperus's one- and two-term theorem, including Chang's γ = 1 case). -/
def ClassC (β : Ordinal.{u}) : Prop :=
  3 ≤ β ∧ ∃ γ : Ordinal.{u}, β = ω ^ γ ∧ indecCount γ ≤ 2

/-- **Class D** — `β = ω^γ ≥ 3` with `γ` a sum of exactly three indecomposables.
**THIS IS THE OPEN CASE OF ERDŐS 592.** -/
def ClassD (β : Ordinal.{u}) : Prop :=
  3 ≤ β ∧ ∃ γ : Ordinal.{u}, β = ω ^ γ ∧ indecCount γ = 3

/-- **Class E** — `β = ω^γ ≥ 3` with `γ` a sum of four or more indecomposables.
Literature verdict: FALSE (Schipperus [Sc10]). -/
def ClassE (β : Ordinal.{u}) : Prop :=
  3 ≤ β ∧ ∃ γ : Ordinal.{u}, β = ω ^ γ ∧ 4 ≤ indecCount γ

theorem isPrincipal_of_isOpow {β : Ordinal.{u}} (h : ∃ γ : Ordinal.{u}, β = ω ^ γ) :
    IsPrincipal (· + ·) β := by
  obtain ⟨γ, rfl⟩ := h
  exact isPrincipal_add_omega0_opow γ

theorem gamma_unique {γ δ : Ordinal.{u}} (h : (ω : Ordinal.{u}) ^ γ = ω ^ δ) : γ = δ :=
  (Ordinal.opow_right_inj one_lt_omega0).1 h

/-- **The classification is exhaustive.** Every ordinal lies in at least one of the five classes.
This is what "the remaining open case appears to be γ a sum of three indecomposables" actually
amounts to, now kernel-checked rather than asserted. -/
theorem frontier_exhaustive (β : Ordinal.{u}) :
    ClassA β ∨ ClassB β ∨ ClassC β ∨ ClassD β ∨ ClassE β := by
  rcases lt_or_ge β 3 with h | h
  · exact Or.inl h
  by_cases hp : IsPrincipal (· + ·) β
  · rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hp with rfl | ⟨γ, hγ⟩
    · exact absurd (lt_of_lt_of_le zero_lt_three h) (lt_irrefl 0)
    · have hγ' : β = (ω : Ordinal.{u}) ^ γ := hγ.symm
      rcases lt_trichotomy (indecCount γ) 3 with h3 | h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h, γ, hγ', by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, γ, hγ', h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, γ, hγ', by omega⟩)))
  · exact Or.inr (Or.inl ⟨h, hp⟩)

/-- **The classification is mutually exclusive.** No ordinal lies in two of the five classes. -/
theorem frontier_exclusive (β : Ordinal.{u}) :
    (ClassA β → ¬ ClassB β ∧ ¬ ClassC β ∧ ¬ ClassD β ∧ ¬ ClassE β) ∧
    (ClassB β → ¬ ClassC β ∧ ¬ ClassD β ∧ ¬ ClassE β) ∧
    (ClassC β → ¬ ClassD β ∧ ¬ ClassE β) ∧
    (ClassD β → ¬ ClassE β) := by
  refine ⟨fun hA => ⟨?_, ?_, ?_, ?_⟩, fun hB => ⟨?_, ?_, ?_⟩, fun hC => ⟨?_, ?_⟩, fun hD => ?_⟩
  · exact fun hB => absurd (lt_of_lt_of_le hA hB.1) (lt_irrefl _)
  · exact fun hC => absurd (lt_of_lt_of_le hA hC.1) (lt_irrefl _)
  · exact fun hD => absurd (lt_of_lt_of_le hA hD.1) (lt_irrefl _)
  · exact fun hE => absurd (lt_of_lt_of_le hA hE.1) (lt_irrefl _)
  · rintro ⟨-, γ, hγ, -⟩; exact hB.2 (isPrincipal_of_isOpow ⟨γ, hγ⟩)
  · rintro ⟨-, γ, hγ, -⟩; exact hB.2 (isPrincipal_of_isOpow ⟨γ, hγ⟩)
  · rintro ⟨-, γ, hγ, -⟩; exact hB.2 (isPrincipal_of_isOpow ⟨γ, hγ⟩)
  · rintro ⟨-, δ, hδ, hcδ⟩
    obtain ⟨γ, hγ, hcγ⟩ := hC.2
    have hEq : (ω : Ordinal.{u}) ^ γ = ω ^ δ := by rw [← hγ, ← hδ]
    have hgd : γ = δ := gamma_unique hEq
    subst hgd; omega
  · rintro ⟨-, δ, hδ, hcδ⟩
    obtain ⟨γ, hγ, hcγ⟩ := hC.2
    have hEq : (ω : Ordinal.{u}) ^ γ = ω ^ δ := by rw [← hγ, ← hδ]
    have hgd : γ = δ := gamma_unique hEq
    subst hgd; omega
  · rintro ⟨-, δ, hδ, hcδ⟩
    obtain ⟨γ, hγ, hcγ⟩ := hD.2
    have hEq : (ω : Ordinal.{u}) ^ γ = ω ^ δ := by rw [← hγ, ← hδ]
    have hgd : γ = δ := gamma_unique hEq
    subst hgd; omega

/-! ## 6. Where the known instances land

Four independent cross-checks that the classification reproduces the literature. -/

/-- Erdős 590 (`α = ω^ω`, i.e. `β = ω`): lands in class C, the class Chang [Ch72] settled TRUE. -/
theorem omega_mem_ClassC : ClassC (ω : Ordinal.{u}) := by
  refine ⟨le_of_lt three_lt_omega0, 1, (opow_one ω).symm, ?_⟩
  rw [indecCount_one]
  omega

/-- Erdős 591 (`α = ω^(ω^2)`, i.e. `β = ω^2`): lands in class C, the class Schipperus [Sc10]
settled TRUE. -/
theorem omega_sq_mem_ClassC : ClassC ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) := by
  refine ⟨three_le_omega0_opow two_ne_zero', 2, rfl, ?_⟩
  rw [indecCount_two]

/-- Specker's negative range `3 ≤ β < ω`: every such `β` lands in class B, the Galvin–Larson
class known FALSE. (So Galvin–Larson subsumes Specker's negative result.) -/
theorem nat_mem_ClassB {n : ℕ} (hn : 3 ≤ n) : ClassB ((n : ℕ) : Ordinal.{u}) := by
  have h3n : ((3 : ℕ) : Ordinal.{u}) ≤ ((n : ℕ) : Ordinal.{u}) := by exact_mod_cast hn
  have h3n' : (3 : Ordinal.{u}) ≤ ((n : ℕ) : Ordinal.{u}) := by simpa using h3n
  refine ⟨h3n', ?_⟩
  intro hp
  rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hp with h0 | ⟨γ, hγ⟩
  · rw [h0] at h3n'
    exact absurd (lt_of_lt_of_le zero_lt_three h3n') (lt_irrefl 0)
  · have hγ' : (ω : Ordinal.{u}) ^ γ = ((n : ℕ) : Ordinal.{u}) := hγ
    rcases eq_or_ne γ 0 with rfl | hγ0
    · rw [opow_zero] at hγ'
      rw [← hγ'] at h3n'
      exact absurd (lt_of_lt_of_le one_lt_three h3n') (lt_irrefl _)
    · have h1 : (1 : Ordinal.{u}) ≤ γ := Order.one_le_iff_ne_zero.2 hγ0
      have hw : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) ≤ ω ^ γ :=
        Ordinal.opow_le_opow_right omega0_pos h1
      rw [opow_one, hγ'] at hw
      exact absurd (lt_of_lt_of_le (Ordinal.natCast_lt_omega0 n) hw) (lt_irrefl _)

/-- The exponent `ω^3` belongs to the exactly-three-term class.
This is a membership theorem, with no Ramsey verdict in its conclusion. -/
theorem omega_pow_three_mem_ClassD : ClassD ((ω : Ordinal.{u}) ^ (3 : Ordinal.{u})) :=
  ⟨three_le_omega0_opow three_ne_zero, 3, rfl, indecCount_three⟩

/-- The exactly-three-term class is nonempty. -/
theorem ClassD_nonempty : ∃ β : Ordinal.{u}, ClassD β :=
  ⟨_, omega_pow_three_mem_ClassD⟩

/-- An ordinal with exactly three indecomposable summands is at least `3`. (`0, 1, 2` have
counts `0, 1, 2`.) -/
theorem three_le_of_indecCount_three {γ : Ordinal.{u}} (hc : indecCount γ = 3) :
    (3 : Ordinal.{u}) ≤ γ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (hlt.trans three_lt_omega0)
  have hn3 : ((n : ℕ) : Ordinal.{u}) < ((3 : ℕ) : Ordinal.{u}) := by simpa using hlt
  have hn : n < 3 := by exact_mod_cast hn3
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rw [show ((0 : ℕ) : Ordinal.{u}) = 0 by simp, indecCount_zero] at hc; omega
  · rw [show ((1 : ℕ) : Ordinal.{u}) = 1 by simp, indecCount_one] at hc; omega
  · rw [show ((2 : ℕ) : Ordinal.{u}) = 2 by simp, indecCount_two] at hc; omega

/-- Every member of the exactly-three-term class is at least `ω^3`. -/
theorem omega_pow_three_least {β : Ordinal.{u}} (h : ClassD β) :
    (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) ≤ β := by
  obtain ⟨-, γ, rfl, hc⟩ := h
  exact Ordinal.opow_le_opow_right omega0_pos (three_le_of_indecCount_three hc)

/-- `ω^3` is the minimum of class D, stated as a single fact. -/
theorem ClassD_least : ClassD ((ω : Ordinal.{u}) ^ (3 : Ordinal.{u})) ∧
    ∀ β : Ordinal.{u}, ClassD β → (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) ≤ β :=
  ⟨omega_pow_three_mem_ClassD, fun _ h => omega_pow_three_least h⟩

/-- The exponent `ω^4` belongs to the class with at least four CNF terms.
Applying a Ramsey verdict to this membership requires its separate proof. -/
theorem omega_pow_four_mem_ClassE : ClassE ((ω : Ordinal.{u}) ^ (4 : Ordinal.{u})) := by
  refine ⟨three_le_omega0_opow four_ne_zero, 4, rfl, ?_⟩
  rw [indecCount_four]


/-! ## Canonical predicate and countable scope -/

/-- A wrapper around the exact upstream predicate, not a copied definition. -/
def Ramsey (β : Ordinal.{u}) : Prop :=
  OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3

/-- Passing from an exponent to its omega power preserves countability in both
directions. This keeps all subsequent literature interfaces in the registered
countable domain. -/
theorem countable_omega_power_iff (γ : Ordinal.{u}) :
    (ω ^ γ).card ≤ ℵ₀ ↔ γ.card ≤ ℵ₀ := by
  constructor
  · intro h
    exact (Ordinal.card_le_card (Ordinal.right_le_opow γ one_lt_omega0)).trans h
  · intro h
    calc
      (ω ^ γ).card ≤ max ℵ₀ (max (ω : Ordinal.{u}).card γ.card) :=
        Ordinal.card_opow_le _ _
      _ ≤ ℵ₀ := max_le le_rfl (max_le (by simp) h)

/-- The exponent witnessing a countable three-term instance is itself
countable. This theorem is ordinal arithmetic, not a Ramsey verdict. -/
theorem countable_ClassD_witness {β : Ordinal.{u}}
    (hβ : β.card ≤ ℵ₀) (hD : ClassD β) :
    ∃ γ : Ordinal.{u}, γ.card ≤ ℵ₀ ∧ β = ω ^ γ ∧ indecCount γ = 3 := by
  obtain ⟨γ, hγ, hc⟩ := hD.2
  refine ⟨γ, ?_, hγ, hc⟩
  apply (countable_omega_power_iff γ).mp
  simpa only [← hγ] using hβ

/-- Conditional reduction with all four settled-region verdicts exposed as
proof arguments. It does not discharge any of those arguments, and its
right side is not proposed as an answer to the open classification problem. -/
theorem countable_reduces_to_ClassD
    (hA : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassA β → Ramsey β)
    (hB : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassB β → ¬ Ramsey β)
    (hC : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassC β → Ramsey β)
    (hE : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassE β → ¬ Ramsey β)
    (β : Ordinal.{u}) (hβ : β.card ≤ ℵ₀) :
    Ramsey β ↔ (ClassA β ∨ ClassC β ∨ (ClassD β ∧ Ramsey β)) := by
  constructor
  · intro hp
    rcases frontier_exhaustive β with h | h | h | h | h
    · exact Or.inl h
    · exact (hB β hβ h hp).elim
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, hp⟩)
    · exact (hE β hβ h hp).elim
  · rintro (h | h | ⟨_, h⟩)
    · exact hA β hβ h
    · exact hC β hβ h
    · exact h

/-- Assembly if a complete positive theorem for every countable three-term
instance is eventually supplied. The unresolved frontier is an explicit
hypothesis; this is not a proof of the upstream problem. -/
theorem countable_classification_of_ClassD_positive
    (hA : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassA β → Ramsey β)
    (hB : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassB β → ¬ Ramsey β)
    (hC : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassC β → Ramsey β)
    (hD : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassD β → Ramsey β)
    (hE : ∀ β : Ordinal.{u}, β.card ≤ ℵ₀ → ClassE β → ¬ Ramsey β)
    (β : Ordinal.{u}) (hβ : β.card ≤ ℵ₀) :
    Ramsey β ↔ (ClassA β ∨ ClassC β ∨ ClassD β) := by
  rw [countable_reduces_to_ClassD hA hB hC hE β hβ]
  constructor
  · rintro (h | h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, hD β hβ h⟩)

end W19OrdinalFrontier

