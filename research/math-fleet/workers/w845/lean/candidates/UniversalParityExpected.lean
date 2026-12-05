import OMAStatements.S_mo_151173

open OMA.S_mo_151173 PowerSeries

/-- Independent goal stated directly with the registered signedFactor and
the product in OMA.S_mo_151173.main. -/
def W845Expected : Prop :=
  (∀ (k : ℕ) (e : ℕ → ℤ), (∀ j, e j = 1 ∨ e j = -1) →
    PowerSeries.map (Int.castRingHom (ZMod 2)) (signedFactor k e) =
      PowerSeries.mk (fun n => if k ∣ n then (1 : ZMod 2) else 0)) ∧
  (∀ (ε : ℕ → ℕ → ℤ), (∀ k j, ε k j = 1 ∨ ε k j = -1) → ∀ m : ℕ,
    let a : ℤ := coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (ε k))
    let b : ℤ := coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (fun _ => 1))
    ((a : ZMod 2) = (b : ZMod 2)) ∧
      (a ∈ ({-1, 0, 1} : Set ℤ) →
        ((2 : ℤ) ∣ b ↔ a = 0) ∧ (¬ ((2 : ℤ) ∣ b) ↔ a = -1 ∨ a = 1)))
