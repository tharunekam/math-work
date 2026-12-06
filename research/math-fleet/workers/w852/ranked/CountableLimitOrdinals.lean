import CountableOrdinalPowers
import FiniteOrdinalPlan
import CountableNormalForm

/-! The registered path-or-independent-set property on every countable limit ordinal. -/

namespace OrdinalRay

open Ordinal Order
open scoped Cardinal

/-- Left multiplication by omega makes every exponent in Cantor normal form
positive. Its finite list of natural-number coefficients therefore gives
finitely many requests for nonzero countable powers of omega. -/
theorem countable_block_plan (β : Ordinal.{0}) (countable : β.card ≤ Cardinal.aleph0) :
    Nonempty (OrdinalPlan (ω*β)) := by
  refine countable_omega_multiple_of_add_opow (fun α => Nonempty (OrdinalPlan α))
    ⟨OrdinalPlan.zero⟩ (fun _ _ hp hq => ⟨hp.some.add hq.some⟩) ?_ β countable
  intro δ hδ nz
  obtain ⟨P⟩ := OrdinalModel.countable_power_model δ hδ nz
  exact ⟨OrdinalPlan.singleton P⟩

/-- Every countable limit ordinal satisfies the original graph-theoretic
partition property for unrestricted simple graphs. -/
theorem at_countable_limit (α : Ordinal.{0}) (limit : IsSuccLimit α)
    (countable : α.card ≤ Cardinal.aleph0) : Erdos601.HasPathOrIndepSetOfType.{0} α := by
  obtain ⟨β, rfl⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp limit.isSuccPrelimit
  have cβ : β.card ≤ Cardinal.aleph0 :=
    (Ordinal.card_le_card (Ordinal.le_mul_right β Ordinal.omega0_pos)).trans countable
  exact (countable_block_plan β cβ).some.partition

end OrdinalRay

#print axioms OrdinalRay.countable_block_plan
#print axioms OrdinalRay.at_countable_limit
