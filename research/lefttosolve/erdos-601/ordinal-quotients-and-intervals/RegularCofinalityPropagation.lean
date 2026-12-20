import CofinalityEndpoint

/-! # Iterating reflection across regular-cardinal products -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601
open scoped Cardinal

/-- Iterate the closed cofinality interval across any finite number of
right multiplications by the same infinite regular initial ordinal. -/
theorem at_principal_of_at_regular_power (κ : Ordinal.{0}) (t : Cardinal.{0}) (reg : t.IsRegular)
    (pos : 0 < κ) (closed : Ordinal.IsPrincipal (· + ·) κ) (cf : κ.cof = t)
    (n : ℕ) {β : Ordinal.{0}} (lo : κ ≤ β) (hi : β ≤ κ * t.ord ^ n)
    (good : HasPathOrIndepSetOfType β) : HasPathOrIndepSetOfType κ := by
  let L (i : ℕ) := κ * t.ord ^ i
  have start : L 0 = κ := by simp [L]
  have step (i : ℕ) : L (i+1) = L i * t.ord := by simp only [L, pow_succ, mul_assoc]
  have one : 1 < t.ord := Ordinal.one_lt_omega0.trans_le (by
    simpa only [← Cardinal.ord_aleph0] using Cardinal.ord_le_ord.mpr reg.aleph0_le)
  have ordPos : 0 < t.ord := zero_lt_one.trans one
  have mono : Monotone L := monotone_nat_of_le_succ fun i => by
    rw [step]
    simpa only [mul_one] using mul_le_mul_right one.le (L i)
  have props (i : ℕ) : 0 < L i ∧ Ordinal.IsPrincipal (· + ·) (L i) ∧ (L i).cof = t := by
    induction i with
    | zero => simpa only [start] using And.intro pos (And.intro closed cf)
    | succ i ih =>
      rw [step]
      exact ⟨mul_pos ih.1 ordPos,
        Ordinal.isPrincipal_add_mul_of_isPrincipal_add _ one.ne' (Ordinal.isPrincipal_add_ord reg.aleph0_le),
        (Ordinal.cof_mul ih.1.ne' (Cardinal.isSuccLimit_ord reg.aleph0_le).isSuccPrelimit).trans reg.cof_ord⟩
  change β ≤ L n at hi
  induction n generalizing β with
  | zero =>
    have eq : β = κ := le_antisymm (hi.trans_eq start) lo
    exact eq ▸ good
  | succ n ih =>
    by_cases lower : β ≤ L n
    · exact ih lo good lower
    · obtain ⟨live, principal, cofinality⟩ := props n
      have transfer := at_principal_of_at_cofinality_closed_interval live principal
        (by simpa only [cofinality] using reg.aleph0_le) (le_of_not_ge lower)
        (by simpa only [cofinality, ← step] using hi) good
      exact ih (start ▸ mono (Nat.zero_le n)) transfer le_rfl

/-- A negative principal ordinal κ of infinite cofinality t propagates
through the entire half-open interval [κ, κ·ord(t)^ω). -/
theorem at_principal_of_at_regular_interval (κ : Ordinal.{0}) (t : Cardinal.{0}) (reg : t.IsRegular)
    (pos : 0 < κ) (closed : Ordinal.IsPrincipal (· + ·) κ) (cf : κ.cof = t)
    {β : Ordinal.{0}} (lo : κ ≤ β) (hi : β < κ * t.ord ^ (ω : Ordinal.{0}))
    (good : HasPathOrIndepSetOfType β) : HasPathOrIndepSetOfType κ := by
  have divided := (Ordinal.lt_mul_iff_div_lt pos.ne').mp hi
  have nz : t.ord ≠ 0 := (Ordinal.omega0_pos.trans_le (by
    simpa only [← Cardinal.ord_aleph0] using Cardinal.ord_le_ord.mpr reg.aleph0_le)).ne'
  obtain ⟨d, finite, more⟩ :=
    (Ordinal.lt_opow_of_isSuccLimit nz Ordinal.isSuccLimit_omega0).mp divided
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp finite
  rw [Ordinal.opow_natCast] at more
  exact at_principal_of_at_regular_power κ t reg pos closed cf n lo
    ((Ordinal.lt_mul_iff_div_lt pos.ne').mpr more).le good

end OrdinalRay

#print axioms OrdinalRay.at_principal_of_at_regular_power
#print axioms OrdinalRay.at_principal_of_at_regular_interval
