/- SPDX-License-Identifier: Apache-2.0
Every countable ordinal in any universe is the lift of a countable
ordinal of Type 0; transport of the delta+4 negative form. -/
import W19CountableLevelInterface
namespace W19CountableDownlift
open Ordinal Cardinal
universe u

theorem exists_small (δ : Ordinal.{u}) (hδ : δ.card ≤ ℵ₀) :
    ∃ d : Ordinal.{0}, d.card≤ℵ₀ ∧ Ordinal.lift.{u} d=δ := by
  have bound : δ < Ordinal.lift.{u} (Order.succ (ℵ₀ : Cardinal.{0})).ord := by
    rw [Cardinal.lift_ord,Cardinal.lift_succ,Cardinal.lift_aleph0,Cardinal.lt_ord,Order.lt_succ_iff]
    exact hδ
  obtain ⟨d,hd,eq⟩ := Ordinal.lt_lift_iff.mp bound
  exact ⟨d,(Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hd)),eq⟩

theorem add_four_transfer (small : ∀ d : Ordinal.{0}, d.card≤ℵ₀ →
    ¬OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} (d+4)))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ Ordinal.lift.{u} (d+4))) 3)
    (δ : Ordinal.{u}) (hδ : δ.card≤ℵ₀) :
    ¬OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (δ+4)))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (δ+4))) 3 := by
  obtain ⟨d,hd,rfl⟩ := exists_small δ hδ
  simpa only [Ordinal.lift_add,Ordinal.lift_ofNat] using small d hd
end W19CountableDownlift
