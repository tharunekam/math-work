/-
SPDX-License-Identifier: Apache-2.0

Assembly of the countable Galvin--Larson negative region from actual
successor and infinite-tail pinning constructions and a CNF decomposition.
This module does not supply the other hypotheses of the conditional
Erdos592 frontier reduction or solve the full registered problem.
-/

import W19PinningSuccessor
import W19PinningLimit
import W19DecomposableLimit

namespace W19ClassBNegative

open Cardinal Ordinal Order W19OrdinalFrontier W19PinningTransfer

universe u

/-- Every countable ClassB exponent has a genuine pinning map from its
omega power to omega cubed (full-type images, without a surjectivity assertion). -/
theorem countable_ClassB_pins_cube (β : Ordinal.{u})
    (hβ : β.card ≤ ℵ₀) (hB : ClassB β) :
    Pins (ω ^ β) ((ω : Ordinal.{u}) ^ 3) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with rfl | ⟨δ, rfl⟩ | hlim
  · exact (hB.2 Ordinal.isPrincipal_zero).elim
  · have hδ : δ.card ≤ ℵ₀ := (Ordinal.card_le_card (Order.le_succ δ)).trans hβ
    have hlarge : 2 ≤ δ := by
      apply Order.succ_le_succ_iff.mp
      simpa only [Order.succ_eq_add_one, show (2 : Ordinal.{u}) + 1 = 3 by norm_num]
        using hB.1
    simpa only [Order.succ_eq_add_one] using
      W19PinningSuccessor.omega_successor_pins_cube δ hδ hlarge
  · obtain ⟨ρ, σ, hρ, hσ, hω, hσρ, heq⟩ :=
      W19DecomposableLimit.countable_decomposition_of_nonprincipal_limit β hβ hB.2 hlim
    rw [heq]
    exact W19PinningLimit.omega_decomposed_pins_cube ρ σ hρ hσ hσρ hω

/-- The precise hB interface required by the checked frontier reduction,
with the canonical Ramsey predicate and countability premise unchanged. -/
theorem countable_ClassB_negative (β : Ordinal.{u})
    (hβ : β.card ≤ ℵ₀) (hB : ClassB β) : ¬ Ramsey β := by
  exact (countable_ClassB_pins_cube β hβ hB).negative 3
    (W19SpeckerNegative.ordinalCardinalRamsey_nat_ge_three_false (by omega : 3 ≤ 3))

end W19ClassBNegative
