import BSDResearch.RegisteredUniform

open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

/-- A numerical bound on periods is enough. Its factorial is a common multiple. -/
theorem finite_registered_sha_iff_bounded_periods
    (hp : ∀ p : ℕ, p.Prime → Finite {x : sha E // scaleClass E p x = zeroClass E}) :
    Finite (sha E) ↔ ∃ B : ℕ, ∀ x : sha E, shaPeriod E x ≤ B := by
  constructor
  · intro hf
    obtain ⟨n, hn, hall⟩ := (finite_registered_sha_iff_uniform E hp).1 hf
    exact ⟨n, fun x => Nat.le_of_dvd hn ((shaPeriod_dvd_iff E x n).2 (hall x))⟩
  · rintro ⟨B, hB⟩
    refine (finite_registered_sha_iff_uniform E hp).2 ⟨B.factorial, Nat.factorial_pos B, ?_⟩
    intro x
    exact (shaPeriod_dvd_iff E x B.factorial).1
      (Nat.dvd_factorial (shaPeriod_pos E x) (hB x))

/-- It suffices to bound the number of distinct values of one cocycle
representative of each class, allowing the representative to vary with the class. -/
theorem finite_registered_sha_of_bounded_representatives
    (hp : ∀ p : ℕ, p.Prime → Finite {x : sha E // scaleClass E p x = zeroClass E})
    (B : ℕ) (bounded : ∀ x : sha E, ∃ c : locallyTrivialCocycles E,
      Quot.mk _ c = x ∧ Nat.card (Set.range c.val) ≤ B) :
    Finite (sha E) := by
  apply (finite_registered_sha_iff_bounded_periods E hp).2
  refine ⟨B, ?_⟩
  intro x
  obtain ⟨c, rfl, hcard⟩ := bounded x
  exact (Nat.le_of_dvd (representative_annihilator E c).1
    (shaPeriod_dvd_representative_image E c)).trans hcard

end

end BSDResearch

#print axioms BSDResearch.finite_registered_sha_iff_bounded_periods
#print axioms BSDResearch.finite_registered_sha_of_bounded_representatives
