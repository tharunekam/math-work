import OMAStatements.S_mo_151173

/-!
The sign-independent parity restriction for the nine-factor question was
reported by @i-kacba on 2026-11-30. This file formalizes the coefficient
restriction for the registered statement. It makes no periodicity assumption.
-/

namespace MathFleet.W845

open OMA.S_mo_151173 PowerSeries

/-- The shifted product in the registered question. -/
noncomputable def signedNine (e : ℕ → ℕ → ℤ) : PowerSeries ℤ :=
  X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (e k)

/-- The generating function for ordinary partitions with largest part nine. -/
noncomputable def ordinaryNine : PowerSeries ℤ := signedNine (fun _ _ => 1)

theorem factor_mod_two (k : ℕ) (e : ℕ → ℤ) (hs : ∀ j, e j = 1 ∨ e j = -1) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (signedFactor k e) =
      PowerSeries.mk (fun m => if k ∣ m then (1 : ZMod 2) else 0) := by
  apply PowerSeries.ext
  intro m
  simp only [PowerSeries.coeff_map, signedFactor, PowerSeries.coeff_mk]
  by_cases hd : k ∣ m
  · rcases hs (m / k) with hp | hn
    · simp only [if_pos hd, hp, map_one]
    · simpa only [if_pos hd, hn, map_neg, map_one] using (by decide : (-1 : ZMod 2) = 1)
  · simp only [if_neg hd, map_zero]

private theorem coeff_mod_two (e : ℕ → ℕ → ℤ) (hs : ∀ k j, e k j = 1 ∨ e k j = -1)
    (m : ℕ) :
    ((PowerSeries.coeff m (signedNine e) : ℤ) : ZMod 2) =
      ((PowerSeries.coeff m ordinaryNine : ℤ) : ZMod 2) := by
  have hf (k : ℕ) :
      PowerSeries.map (Int.castRingHom (ZMod 2)) (signedFactor k (e k)) =
        PowerSeries.map (Int.castRingHom (ZMod 2)) (signedFactor k (fun _ => 1)) :=
    (factor_mod_two k (e k) (hs k)).trans
      (factor_mod_two k (fun _ => 1) (fun _ => Or.inl rfl)).symm
  have hseries : PowerSeries.map (Int.castRingHom (ZMod 2)) (signedNine e) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) ordinaryNine := by
    simp only [ordinaryNine, signedNine, map_mul, map_prod, hf]
  simpa only [PowerSeries.coeff_map, Int.coe_castRingHom] using
    (congrArg (fun q : PowerSeries (ZMod 2) => PowerSeries.coeff m q) hseries)

private theorem classify_of_flat {a b : ℤ} (hab : (a : ZMod 2) = (b : ZMod 2))
    (hflat : a ∈ ({-1, 0, 1} : Set ℤ)) :
    ((2 : ℤ) ∣ b ↔ a = 0) ∧ (¬ ((2 : ℤ) ∣ b) ↔ a = -1 ∨ a = 1) := by
  have hdiv : (2 : ℤ) ∣ b ↔ (2 : ℤ) ∣ a := by
    calc
      (2 : ℤ) ∣ b ↔ (b : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).symm
      _ ↔ (a : ZMod 2) = 0 := by rw [hab]
      _ ↔ (2 : ℤ) ∣ a := ZMod.intCast_zmod_eq_zero_iff_dvd a 2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hflat
  simp only [hdiv]
  rcases hflat with h | h | h <;> subst a <;> decide

/-- All signs give the ordinary coefficient parity. A single flat coefficient
is zero exactly at even ordinary coefficients, and is a sign exactly at odd ones. -/
theorem universal_parity :
    (∀ (k : ℕ) (e : ℕ → ℤ), (∀ j, e j = 1 ∨ e j = -1) →
      PowerSeries.map (Int.castRingHom (ZMod 2)) (signedFactor k e) =
        PowerSeries.mk (fun m => if k ∣ m then (1 : ZMod 2) else 0)) ∧
    (∀ (e : ℕ → ℕ → ℤ), (∀ k j, e k j = 1 ∨ e k j = -1) → ∀ m : ℕ,
      let a : ℤ := PowerSeries.coeff m (signedNine e)
      let b : ℤ := PowerSeries.coeff m ordinaryNine
      ((a : ZMod 2) = (b : ZMod 2)) ∧
        (a ∈ ({-1, 0, 1} : Set ℤ) →
          ((2 : ℤ) ∣ b ↔ a = 0) ∧ (¬ ((2 : ℤ) ∣ b) ↔ a = -1 ∨ a = 1))) := by
  refine ⟨factor_mod_two, ?_⟩
  intro e hs m
  exact ⟨coeff_mod_two e hs m, classify_of_flat (coeff_mod_two e hs m)⟩

end MathFleet.W845
