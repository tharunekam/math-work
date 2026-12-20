import OrdinalProductModel
import CofinalPowers

/-! Tree presentations for omega to each nonzero countable ordinal exponent. -/

namespace OrdinalRay.OrdinalModel

open Ordinal Order
open scoped Cardinal

/-- A nonzero countable exponent admits a presentation that can itself serve
as a branch at higher countable limit stages. -/
theorem countable_power_model (δ : Ordinal.{0}) (countable : δ.card ≤ Cardinal.aleph0)
    (nonzero : δ ≠ 0) : Nonempty (OrdinalModel (ω ^ δ)) := by
  classical
  induction δ using Ordinal.limitRecOn with
  | zero => exact (nonzero rfl).elim
  | add_one γ ih =>
    by_cases hz : γ = 0
    · subst γ
      simpa using (show Nonempty (OrdinalModel ω) from ⟨omegaModel⟩)
    · have smaller : γ.card ≤ Cardinal.aleph0 :=
        (Ordinal.card_le_card ((lt_succ γ).le : γ ≤ γ+1)).trans countable
      obtain ⟨P⟩ := ih smaller hz
      simpa only [Ordinal.opow_add_one] using (show Nonempty (OrdinalModel (ω ^ γ * ω)) from ⟨P.timesOmega⟩)
  | limit δ hl ih =>
    obtain ⟨f, inc, inside, cofinality⟩ := cofinal_exponents δ hl countable
    have smaller (n : ℕ) : (f n).card ≤ Cardinal.aleph0 :=
      (Ordinal.card_le_card (inside n).2.le).trans countable
    let P (n : ℕ) := (ih (f n) (inside n).2 (smaller n) (inside n).1.ne').some
    exact ⟨cofinal (fun n => ω ^ f n) P
      (fun n => Ordinal.opow_le_opow_right Ordinal.omega0_pos (inside n).2.le)
      (omega_powers_cofinal nonzero f inc cofinality)⟩

theorem at_omega_pow_countable (δ : Ordinal.{0}) (countable : δ.card ≤ Cardinal.aleph0)
    (nonzero : δ ≠ 0) : Erdos601.HasPathOrIndepSetOfType.{0} (ω ^ δ) :=
  (countable_power_model δ countable nonzero).some.partition

end OrdinalRay.OrdinalModel

#print axioms OrdinalRay.OrdinalModel.countable_power_model
#print axioms OrdinalRay.OrdinalModel.at_omega_pow_countable
