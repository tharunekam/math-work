import BSDResearch.RegisteredUniform
import BSDResearch.PrimaryTower

open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture

namespace BSDResearch

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (E : Affine K)

private theorem value_scale_eq_iff (n : ℕ) (x y : sha E) :
    n • valueEquiv E x = valueEquiv E y ↔ scaleClass E n x = y := by
  rw [← valueEquiv_scale]
  exact (valueEquiv E).injective.eq_iff

private theorem value_scale_zero_iff (n : ℕ) (x : sha E) :
    n • valueEquiv E x = 0 ↔ scaleClass E n x = zeroClass E := by
  rw [← valueEquiv_zero E]
  exact value_scale_eq_iff E n x (zeroClass E)

/-- An infinite compatible sequence of classes of strictly increasing p-power
order in the exact quotient appearing in the registered BSD statement. -/
def registeredPowerTower (p : ℕ) : Prop :=
  ∃ f : ℕ → sha E, (∀ i, scaleClass E (p ^ (i + 1)) (f i) = zeroClass E ∧
    scaleClass E (p ^ i) (f i) ≠ zeroClass E) ∧ ∀ i, scaleClass E p (f (i + 1)) = f i

private theorem value_tower_iff (p : ℕ) :
    (∃ g : ℕ → valueSubgroup E,
      (∀ i, p ^ (i + 1) • g i = 0 ∧ p ^ i • g i ≠ 0) ∧
      ∀ i, p • g (i + 1) = g i) ↔ registeredPowerTower E p := by
  constructor
  · rintro ⟨g, hg, step⟩
    let f (i : ℕ) := (valueEquiv E).symm (g i)
    have h (i : ℕ) : valueEquiv E (f i) = g i := (valueEquiv E).apply_symm_apply _
    refine ⟨f, fun i => ⟨(value_scale_zero_iff E _ _).1 ?_,
      fun he => (hg i).2 ?_⟩, fun i => (value_scale_eq_iff E _ _ _).1 ?_⟩
    · rw [h]
      exact (hg i).1
    · rw [← h i]
      exact (value_scale_zero_iff E _ _).2 he
    · simpa only [h] using step i
  · rintro ⟨f, hf, step⟩
    exact ⟨fun i => valueEquiv E (f i),
      fun i => ⟨(value_scale_zero_iff E _ _).2 (hf i).1,
        fun he => (hf i).2 ((value_scale_zero_iff E _ _).1 he)⟩,
      fun i => (value_scale_eq_iff E _ _ _).2 (step i)⟩

/-- Once the p-kernel is finite, the registered p-primary part is finite
exactly when no infinite compatible tower of exact power orders exists. -/
theorem finite_registered_primary_iff_no_tower (p : ℕ)
    (hp : Finite {x : sha E // scaleClass E p x = zeroClass E}) :
    Finite {x : sha E // ∃ n : ℕ, scaleClass E (p ^ n) x = zeroClass E} ↔
      ¬ registeredPowerTower E p := by
  let e : {x : sha E // ∃ n : ℕ, scaleClass E (p ^ n) x = zeroClass E} ≃
      {y : valueSubgroup E // ∃ n : ℕ, p ^ n • y = 0} :=
    (valueEquiv E).subtypeEquiv (fun x => by
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (value_scale_zero_iff E _ _).2 hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, (value_scale_zero_iff E _ _).1 hn⟩)
  letI := hp
  have hp' : {y : valueSubgroup E | p • y = 0}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (killedEquiv E p))
  exact e.finite_iff.trans
    ((finite_primary_iff_no_compatible_power_tower p hp').trans (not_congr (value_tower_iff E p)))

end

end BSDResearch

#print axioms BSDResearch.finite_registered_primary_iff_no_tower
