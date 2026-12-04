/-
SPDX-License-Identifier: Apache-2.0
Use a well-founded path encoding of a countable alphabet. The encoded
word set does not need its shortlex image order to agree with leaf order.
-/
import W19TreeBottomTransfer
import W19PrefixRepresentation
namespace W19TreeBottom
open Ordinal Set W19MarkedForest W19FreedomProgram W19PrefixTree
open W19PrefixPrograms W19ThreeOuterBudget W19SuffixBudget W19FourLevelExtraction

theorem exists_bottom (δ : Ordinal.{0}) (hd : δ.card ≤ Cardinal.aleph0) :
    ∃ e : Input δ → W1, Bottom e := by
  have hc : (rank δ 0).card ≤ Cardinal.aleph0 := by
    simpa [rank,expn] using (W19OrdinalFrontier.countable_omega_power_iff _).mpr
      ((W19OrdinalFrontier.countable_omega_power_iff δ).mpr hd)
  obtain ⟨t,ht⟩ := W19PrefixRepresentation.represents (rank δ 0) hc
  obtain ⟨f⟩ := Ordinal.type_eq.mp ((typeInput δ).trans ht.symm)
  let e := OrderIso.ofRelIsoLT f
  exact ⟨fun x => code t (e x),bottom_of_iso t e⟩
end W19TreeBottom
