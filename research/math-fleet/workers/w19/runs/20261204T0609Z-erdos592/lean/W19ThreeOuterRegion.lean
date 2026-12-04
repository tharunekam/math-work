/- SPDX-License-Identifier: Apache-2.0
Close the lower boundary of a whole shifted interval for each nonzero
countable prefix. The upper limit and the zero prefix are not claimed.
-/
import W19SuffixRegion
import W19ThreeOuterNegative
namespace W19ThreeOuterRegion
open Ordinal Cardinal W19OrdinalFrontier
universe u

theorem negative_band (δ β : Ordinal.{u}) (hd : 0<δ) (hc : δ.card ≤ ℵ₀) (hb : β.card ≤ ℵ₀)
    (lo : ω^(δ+3) ≤ β) (hi : β < ω^(δ+ω)) : ¬ Ramsey β := by
  rcases eq_or_lt_of_le lo with h|h
  · rw [←h]; exact W19ThreeOuterNegative.negative δ hd hc
  · exact W19SuffixRegion.negative_band δ β hc hb h hi

theorem first_new : ¬ Ramsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u})+3)) := by
  exact W19ThreeOuterNegative.negative ω Ordinal.omega0_pos
    (by rw [Ordinal.card_omega0])
end W19ThreeOuterRegion
