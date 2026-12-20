import FinalSegmentPartition
import OmegaProductReflection

/-! # Reflection between a principal ordinal and its omega multiple -/

namespace OrdinalRay

open Ordinal Erdos601

/-- Every ordinal between a principal ordinal and its omega multiple, with
both endpoints included, reflects positivity back to the principal ordinal. -/
theorem at_principal_of_at_between {κ β : Ordinal.{0}} (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ) (lo : κ ≤ β) (hi : β ≤ κ * ω)
    (good : HasPathOrIndepSetOfType β) : HasPathOrIndepSetOfType κ := by
  rcases hi.lt_or_eq with strict | rfl
  · let q := β / κ
    let r := β % κ
    have split : κ * q + r = β := Ordinal.div_add_mod _ _
    have bound : r < κ := Ordinal.mod_lt _ pos.ne'
    have qsmall : q < ω := (Ordinal.lt_mul_iff_div_lt pos.ne').mp strict
    have nz : q ≠ 0 := by
      intro z
      have e : r = β := by simpa [z] using split
      exact bound.not_ge (e.symm ▸ lo)
    have blocks : HasPathOrIndepSetOfType (κ * q) :=
      at_multiple_of_at_add_short closed bound (split.symm ▸ good)
    rcases Ordinal.zero_or_succ_or_isSuccLimit q with z | ⟨p, hp⟩ | lim
    · exact (nz z).elim
    · rw [← hp, Ordinal.mul_succ] at blocks
      exact at_right_of_at_add _ _ blocks
    · exact (qsmall.not_ge (Ordinal.omega0_le_of_isSuccLimit lim)).elim
  · exact at_principal_of_at_mul_omega κ pos closed good

/-- For all finite n, a positive instance anywhere from ω^ξ to ω^(ξ+n)
forces positivity at ω^ξ. -/
theorem at_omega_power_of_at_finite_interval (ξ : Ordinal.{0}) (n : ℕ)
    {β : Ordinal.{0}} (lo : ω ^ ξ ≤ β) (hi : β ≤ ω ^ (ξ + n))
    (good : HasPathOrIndepSetOfType β) : HasPathOrIndepSetOfType (ω ^ ξ) := by
  induction n generalizing β with
  | zero =>
    have e : β = ω ^ ξ := le_antisymm (by simpa using hi) lo
    exact e ▸ good
  | succ n ih =>
    let scale : Ordinal.{0} := ω ^ (ξ + n)
    by_cases lower : β ≤ scale
    · exact ih lo lower good
    · have hi' : β ≤ scale * ω := by
        simpa only [Nat.cast_succ, ← add_assoc, Ordinal.opow_add, Ordinal.opow_one, scale] using hi
      have transfer := at_principal_of_at_between (Ordinal.opow_pos _ Ordinal.omega0_pos)
        (Ordinal.isPrincipal_add_omega0_opow (ξ + n)) (le_of_not_ge lower) hi' good
      exact ih (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_self_add)) le_rfl transfer

/-- A negative instance at any omega power propagates throughout an entire
half-open interval, up to the next limit of the finite exponent increments. -/
theorem at_omega_power_of_at_interval (ξ β : Ordinal.{0}) (lo : ω ^ ξ ≤ β)
    (hi : β < ω ^ (ξ + ω)) (good : HasPathOrIndepSetOfType β) :
    HasPathOrIndepSetOfType (ω ^ ξ) := by
  have nz : β ≠ 0 := ((Ordinal.opow_pos ξ Ordinal.omega0_pos).trans_le lo).ne'
  have logarithm := (Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 nz).mp hi
  obtain ⟨d, finite, larger⟩ :=
    (Ordinal.lt_add_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).mp logarithm
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp finite
  exact at_omega_power_of_at_finite_interval ξ n lo
    ((Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 nz).mpr larger).le good

/-- A negative graph at an additively principal κ yields negative instances
throughout [κ, κ·ω^ω), even when κ has countable cofinality. -/
theorem at_principal_of_at_interval {κ β : Ordinal.{0}} (nz : κ ≠ 0)
    (closed : Ordinal.IsPrincipal (· + ·) κ) (lo : κ ≤ β)
    (hi : β < κ * ω ^ (ω : Ordinal.{0})) (good : HasPathOrIndepSetOfType β) :
    HasPathOrIndepSetOfType κ := by
  obtain z | ⟨ξ, eq⟩ := Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp closed
  · exact (nz z).elim
  · rw [← eq] at lo hi ⊢
    rw [← Ordinal.opow_add] at hi
    exact at_omega_power_of_at_interval ξ β lo hi good

/-- At the Erdős–Hajnal–Milner boundary, any positive ordinal in this entire
interval implies a positive answer at the boundary itself. -/
theorem ehm_boundary_of_positive_in_interval (β : Ordinal.{0})
    (lo : (ω_ 1) ^ (ω + 2) ≤ β) (hi : β < (ω_ 1) ^ (ω + 2) * ω ^ (ω : Ordinal.{0}))
    (good : HasPathOrIndepSetOfType β) : HasPathOrIndepSetOfType.{0} ((ω_ 1) ^ (ω + 2)) := by
  have base : Ordinal.IsPrincipal (· + ·) (ω_ 1 : Ordinal.{0}) := by
    simpa using Ordinal.isPrincipal_add_ord (Cardinal.aleph0_le_aleph (1 : Ordinal.{0}))
  exact at_principal_of_at_interval (Ordinal.opow_pos _ (Ordinal.omega_pos 1)).ne'
    (Ordinal.isPrincipal_add_opow_of_isPrincipal_add base _) lo hi good

end OrdinalRay

#print axioms OrdinalRay.at_principal_of_at_between
#print axioms OrdinalRay.at_omega_power_of_at_finite_interval
#print axioms OrdinalRay.at_omega_power_of_at_interval
#print axioms OrdinalRay.at_principal_of_at_interval
#print axioms OrdinalRay.ehm_boundary_of_positive_in_interval
