import RegularCofinalityPropagation
import CanonicalEHM

/-! # Cofinality and reflection at the Erdős–Hajnal–Milner boundary -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601
open scoped Cardinal

/-- The EHM boundary has cofinality aleph-one. -/
theorem ehm_boundary_cofinality : ((ω_ 1 : Ordinal.{0}) ^ (ω + 2)).cof = ℵ₁ := by
  have exp : (ω + 2 : Ordinal.{0}) = (ω + 1) + 1 := by simp only [add_assoc, one_add_one_eq_two]
  rw [exp, Ordinal.opow_add_one]
  exact (Ordinal.cof_mul (Ordinal.opow_pos _ (Ordinal.omega_pos 1)).ne'
    (Cardinal.isSuccLimit_omega 1).isSuccPrelimit).trans Cardinal.cof_omega_one

/-- Every positive instance from the EHM boundary up to the first limit
of its successor exponents forces positivity at the boundary itself. -/
theorem ehm_boundary_of_positive_below_double_omega (β : Ordinal.{0})
    (lo : (ω_ 1) ^ (ω + 2) ≤ β) (hi : β < (ω_ 1) ^ (ω + ω))
    (good : HasPathOrIndepSetOfType β) : HasPathOrIndepSetOfType.{0} ((ω_ 1) ^ (ω + 2)) := by
  have base : Ordinal.IsPrincipal (· + ·) (ω_ 1 : Ordinal.{0}) := by
    simpa using Ordinal.isPrincipal_add_ord (Cardinal.aleph0_le_aleph (1 : Ordinal.{0}))
  have bound : β < ((ω_ 1) ^ (ω + 2)) * (ℵ₁ : Cardinal.{0}).ord ^ (ω : Ordinal.{0}) := by
    rw [Cardinal.ord_aleph, ← Ordinal.opow_add, add_assoc]
    have absorb : (2 : Ordinal.{0}) + ω = ω :=
      (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp Ordinal.isPrincipal_add_omega0) _
        (by simpa only [Nat.cast_ofNat] using Ordinal.natCast_lt_omega0 2)
    rwa [absorb]
  exact at_principal_of_at_regular_interval _ _ Cardinal.isRegular_aleph_one
    (Ordinal.opow_pos _ (Ordinal.omega_pos 1))
    (Ordinal.isPrincipal_add_opow_of_isPrincipal_add base _)
    ehm_boundary_cofinality lo bound good

/-- Conditional classification on the entire range below ω₁^(ω+ω).
If the boundary is negative, exactly the ordinals below the original EHM
cutoff are positive among the limit ordinals in this range. -/
theorem ehm_criterion_below_double_omega_of_boundary_failure
    (negative : ¬ HasPathOrIndepSetOfType.{0} ((ω_ 1) ^ (ω + 2)))
    (β : Ordinal.{0}) (lim : Order.IsSuccLimit β) (hi : β < (ω_ 1) ^ (ω + ω)) :
    HasPathOrIndepSetOfType β ↔ β < (ω_ 1) ^ (ω + 2) := by
  constructor
  · exact fun good => lt_of_not_ge fun lo => negative (ehm_boundary_of_positive_below_double_omega β lo hi good)
  · exact OMA.Erdos601EHM.erdos_hajnal_milner_1970_proof β lim

end OrdinalRay

#print axioms OrdinalRay.ehm_boundary_cofinality
#print axioms OrdinalRay.ehm_boundary_of_positive_below_double_omega
#print axioms OrdinalRay.ehm_criterion_below_double_omega_of_boundary_failure
