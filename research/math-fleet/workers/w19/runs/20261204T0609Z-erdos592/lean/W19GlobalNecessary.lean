/- SPDX-License-Identifier: Apache-2.0
A necessary condition over the complete domain of countable exponents.
-/
import W19FourBlockNegative
import W19ClassBNegative
import W19Specker
namespace W19GlobalNecessary
open Ordinal Cardinal W19OrdinalFrontier
universe u

theorem candidates (β : Ordinal.{u}) (hb : β.card≤ℵ₀) (hr : Ramsey β) :
    ClassA β ∨ ClassC β ∨ ClassD β := by
  rcases frontier_exhaustive β with h|h|h|h|h
  · exact Or.inl h
  · exact (W19ClassBNegative.countable_ClassB_negative β hb h hr).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact (W19FourBlockNegative.countable_ClassE_negative β hb h hr).elim

theorem at_most_three (β : Ordinal.{u}) (hb : β.card≤ℵ₀) (hmin : 3≤β) (hr : Ramsey β) :
    ∃ γ : Ordinal.{u}, γ.card≤ℵ₀ ∧ β=ω^γ ∧ indecCount γ≤3 := by
  rcases candidates β hb hr with hA|hC|hD
  · exact (not_lt_of_ge hmin hA).elim
  · obtain ⟨_,γ,rfl,hγ⟩ := hC
    exact ⟨γ,(countable_omega_power_iff γ).mp hb,rfl,hγ.trans (by decide)⟩
  · obtain ⟨_,γ,rfl,hγ⟩ := hD
    exact ⟨γ,(countable_omega_power_iff γ).mp hb,rfl,hγ.le⟩

theorem classification_of_remaining
    (hc : ∀ β : Ordinal.{u}, β.card≤ℵ₀ → ClassC β → Ramsey β)
    (hd : ∀ β : Ordinal.{u}, β.card≤ℵ₀ → ClassD β → Ramsey β)
    (β : Ordinal.{u}) (hb : β.card≤ℵ₀) : Ramsey β ↔ ClassA β ∨ ClassC β ∨ ClassD β := by
  constructor
  · exact candidates β hb
  · rintro (h|h|h)
    · exact W19Specker.countable_ClassA_positive β hb h
    · exact hc β hb h
    · exact hd β hb h
end W19GlobalNecessary
