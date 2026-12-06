import OMAStatements.S_mo_151173

open PowerSeries OMA.S_mo_151173

namespace MathFleet.W845.Periodic

theorem flat_from_block (period : ℕ) (hp : 0 < period)
    (ε : ℕ → ℕ → ℤ) (hsign : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (hnormal : ∀ k, ε k 0 = 1)
    (Q : ℕ → PowerSeries ℤ) (T : PowerSeries ℤ)
    (hrow : ∀ k ∈ Finset.Icc 1 9,
      signedFactor k (ε k) * (1 - X ^ period) = Q k)
    (hproduct : (∏ k ∈ Finset.Icc 1 9, Q k) = T * (1 - X ^ period) ^ 8)
    (hflat : ∀ m < period, coeff m T ∈ ({-1, 0, 1} : Set ℤ))
    (hlarge : ∀ m, period ≤ m → coeff m T = 0) :
    ∃ signs : ℕ → ℕ → ℤ, (∀ k j, signs k j = 1 ∨ signs k j = -1) ∧
      (∀ k, signs k 0 = 1) ∧ ∀ m : ℕ,
        coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (signs k)) ∈
          ({-1, 0, 1} : Set ℤ) := by
  classical
  let R : PowerSeries ℤ := 1 - X ^ period
  let F : PowerSeries ℤ := ∏ k ∈ Finset.Icc 1 9, signedFactor k (ε k)
  have hcard : (Finset.Icc (1 : ℕ) 9).card = 9 := by decide
  have hprod : F * R ^ 9 = T * R ^ 8 := by
    calc
      F * R ^ 9 = ∏ k ∈ Finset.Icc 1 9, signedFactor k (ε k) * R := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      _ = ∏ k ∈ Finset.Icc 1 9, Q k :=
        Finset.prod_congr rfl (fun k hk => hrow k hk)
      _ = T * R ^ 8 := hproduct
  have hR : R ≠ 0 := by
    intro hz
    have h := congrArg (fun g : PowerSeries ℤ => coeff 0 g) hz
    have hne : (0 : ℕ) ≠ period := Nat.ne_of_lt hp
    simpa [R, PowerSeries.coeff_X_pow, hne, zero_pow (Nat.ne_of_gt hp)] using h
  have hrec : R * F = T := by
    apply mul_right_cancel₀ (pow_ne_zero 8 hR)
    calc
      R * F * R ^ 8 = F * R ^ 9 := by ring
      _ = T * R ^ 8 := hprod
  have bound (m : ℕ) : coeff m F ∈ ({-1, 0, 1} : Set ℤ) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have rel := congrArg (fun g : PowerSeries ℤ => coeff m g) hrec
      change coeff m ((1 - X ^ period) * F) = coeff m T at rel
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul'] at rel
      by_cases hs : m < period
      · rw [if_neg (Nat.not_le.mpr hs), sub_zero] at rel
        rw [rel]
        exact hflat m hs
      · have hle : period ≤ m := Nat.le_of_not_gt hs
        rw [if_pos hle, hlarge m hle] at rel
        rw [sub_eq_zero.mp rel]
        exact ih (m - period) (by omega)
  refine ⟨ε, hsign, hnormal, ?_⟩
  intro m
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs
  · exact bound _
  · simp

end MathFleet.W845.Periodic