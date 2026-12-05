import OMAStatements.S_wp_birch_and_swinnerton_dyer_conjecture

/-!
The canonical height in the registered number-field BSD statement observes the
dyadic orbit of a point. Points whose dyadic orbits agree after finitely many
steps have the same registered height and give the same regulator on a tuple.

@Zrix790 proved the zero-height/torsion criterion on the research desk, using
@coulterj's finite-orbit argument for torsion points. Here the base points are
arbitrary, and their differences are annihilated by powers of two.
-/

namespace OMA.S_wp_birch_and_swinnerton_dyer_conjecture.DyadicRegulator

open WeierstrassCurve Filter
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {E : Affine K}

private theorem orbit_agrees_from {P Q : E.Point} {k n : ℕ}
    (hk : (2 ^ k : ℕ) • P = (2 ^ k : ℕ) • Q) (hn : k ≤ n) :
    (2 ^ n : ℕ) • P = (2 ^ n : ℕ) • Q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm k m, pow_add, mul_nsmul, mul_nsmul, hk]

theorem height_eq_of_dyadic_orbits {P Q : E.Point}
    (h : ∃ k : ℕ, (2 ^ k : ℕ) • P = (2 ^ k : ℕ) • Q) :
    canonicalHeight P = canonicalHeight Q := by
  obtain ⟨k, hk⟩ := h
  unfold canonicalHeight Filter.limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact congrArg (fun R : E.Point ↦ xHeight R / 4 ^ n) (orbit_agrees_from hk hn)

theorem regulator_eq_of_dyadic_orbits {r : ℕ} (P Q : Fin r → E.Point)
    (h : ∀ i, ∃ k : ℕ, (2 ^ k : ℕ) • P i = (2 ^ k : ℕ) • Q i) :
    regulator P = regulator Q := by
  have pair (i j : Fin r) :
      canonicalHeight (P i + P j) = canonicalHeight (Q i + Q j) := by
    apply height_eq_of_dyadic_orbits
    obtain ⟨a, ha⟩ := h i
    obtain ⟨b, hb⟩ := h j
    refine ⟨max a b, ?_⟩
    rw [nsmul_add, nsmul_add, orbit_agrees_from ha (le_max_left a b),
      orbit_agrees_from hb (le_max_right a b)]
  unfold regulator
  apply congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦ |M.det|)
  funext i j
  change (canonicalHeight (P i + P j) - canonicalHeight (P i) - canonicalHeight (P j)) / 2 =
    (canonicalHeight (Q i + Q j) - canonicalHeight (Q i) - canonicalHeight (Q j)) / 2
  rw [pair, height_eq_of_dyadic_orbits (h i), height_eq_of_dyadic_orbits (h j)]

theorem regulator_add_two_primary {r : ℕ} (P T : Fin r → E.Point)
    (hT : ∀ i, ∃ k : ℕ, (2 ^ k : ℕ) • T i = 0) :
    regulator (fun i ↦ P i + T i) = regulator P := by
  apply regulator_eq_of_dyadic_orbits
  intro i
  obtain ⟨k, hk⟩ := hT i
  exact ⟨k, by rw [nsmul_add, hk, add_zero]⟩

/-- If the rational torsion is 2-primary, any two representatives of the
same free-quotient tuple have the same registered regulator. In particular
the tuple in this statement may be the Mordell–Weil basis from the BSD target. -/
theorem regulator_eq_of_lifts_of_two_primary_torsion {r : ℕ}
    (P Q : Fin r → E.Point)
    (hT : ∀ T ∈ Submodule.torsion ℤ E.Point, ∃ k : ℕ, (2 ^ k : ℕ) • T = 0)
    (hQ : ∀ i, (Submodule.torsion ℤ E.Point).mkQ (P i) =
      (Submodule.torsion ℤ E.Point).mkQ (Q i)) :
    regulator P = regulator Q := by
  apply regulator_eq_of_dyadic_orbits
  intro i
  have hmem : P i - Q i ∈ Submodule.torsion ℤ E.Point := by
    rw [← Submodule.ker_mkQ (Submodule.torsion ℤ E.Point), LinearMap.mem_ker,
      map_sub, hQ i, sub_self]
  obtain ⟨k, hk⟩ := hT (P i - Q i) hmem
  exact ⟨k, sub_eq_zero.mp (by simpa only [nsmul_sub] using hk)⟩

end OMA.S_wp_birch_and_swinnerton_dyer_conjecture.DyadicRegulator

#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.DyadicRegulator.height_eq_of_dyadic_orbits
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.DyadicRegulator.regulator_eq_of_dyadic_orbits
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.DyadicRegulator.regulator_add_two_primary
#print axioms OMA.S_wp_birch_and_swinnerton_dyer_conjecture.DyadicRegulator.regulator_eq_of_lifts_of_two_primary_torsion
