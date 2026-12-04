/-
SPDX-License-Identifier: Apache-2.0
Consequences for genuine countable exponents, including complete negative
bands and classification below omega^omega punctured only at omega^3.
-/
import W19SuffixNegative
import W19CountableDownlift
import W19ShiftedBands
namespace W19SuffixRegion
open Ordinal Cardinal W19OrdinalFrontier
universe u

theorem negative_core (δ : Ordinal.{u}) (hc : δ.card ≤ ℵ₀) :
    ¬ Ramsey ((ω : Ordinal.{u}) ^ (δ+4)) :=
  W19CountableDownlift.add_four_transfer W19SuffixNegative.negative_lift δ hc

theorem negative_band (δ β : Ordinal.{u}) (hc : δ.card ≤ ℵ₀) (hb : β.card ≤ ℵ₀)
    (lo : (ω : Ordinal.{u}) ^ (δ+3) < β) (hi : β < ω ^ (δ+ω)) : ¬ Ramsey β :=
  W19ShiftedBands.negative_band_of_suffix negative_core δ β hc hb lo hi

theorem iff_before_omega_omega_except_three (β : Ordinal.{u}) (hc : β.card ≤ ℵ₀)
    (hi : β < (ω : Ordinal.{u}) ^ (ω : Ordinal.{u})) (hne : β ≠ ω ^ (3 : Ordinal.{u})) :
    Ramsey β ↔ β = 0 ∨ β = 1 ∨ β = 2 ∨ β = ω ∨ β = ω ^ (2 : Ordinal.{u}) :=
  W19FiniteCoreFrontier.iff_of_finite_negatives W19SuffixNegative.finite_negative β hc hi hne
end W19SuffixRegion
