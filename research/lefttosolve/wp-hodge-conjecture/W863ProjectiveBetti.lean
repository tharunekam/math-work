import W863SmallRepresentatives
import W863SmallChains
import W863SubdivisionInvariance
import W863FiniteNet
import W863ProjectiveCompact
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Ordinary rational homology of the registered smooth projective set is
finite dimensional. A single finite net gives, in degree j, at most m^(j+1)
templates. Subdivision depth is chosen after the chain; the net and its
templates are independent of the chain. -/

namespace W863ProjectiveBetti

open OMA.S_wp_hodge_conjecture W863FiniteNet W863VertexRounding
open W863SingularClasses W863SubtypeChains W863SupportClasses W863HomologyImage
open W863RegisteredSubdivision W863PrismCoordinates W863SmallRepresentatives

theorem quantizer {E : Type} [PseudoMetricSpace E] {X : Set E} {δ : ℝ}
    (P : Net X δ) (hne : X.Nonempty) :
    ∃ Q : E → ↥P.centers, ∀ x ∈ X, dist (Q x).val x < δ / 2 := by
  classical
  have select (x : E) (hx : x ∈ X) : ∃ i : ↥P.centers, dist i.val x < δ / 2 := by
    obtain ⟨a, ha, near⟩ := P.near x hx
    exact ⟨⟨a, ha⟩, (dist_comm a x).trans_lt near⟩
  obtain ⟨v, hv⟩ := P.centers_nonempty_iff.mpr hne
  let Q : E → ↥P.centers := fun x =>
    if hx : x ∈ X then Classical.choose (select x hx) else ⟨v, hv⟩
  refine ⟨Q, fun x hx => ?_⟩
  simpa only [Q, dif_pos hx] using Classical.choose_spec (select x hx)

theorem exists_supportedClass {E : Type} [TopologicalSpace E] (X : Set E) (j : ℕ)
    (q : rationalHomology j X) :
    ∃ (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a), supportedClass j X a hx hz = q := by
  obtain ⟨c, hc, he⟩ := exists_singularClass j q
  let a := includeChains j X c
  have hx : ChainIn X a := by
    apply (mem_supportedChains X a).mp
    change includeChains j X c ∈ Finsupp.supported ℚ ℚ _
    rw [← range_includeChains]
    exact ⟨c, rfl⟩
  have hz : IsCycle a := (isCycle_includeChains j X c).mpr hc
  have lift : liftChain j X a hx = c := includeChains_injective j X (include_liftChain j X a hx)
  refine ⟨a, hx, hz, ?_⟩
  simpa only [supportedClass, lift] using he

theorem uniform_templates {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ m : ℕ, ∀ j : ℕ, ∃ S : Finset (Simplex j (HSpace n)), S.card ≤ m ^ (j+1) ∧
      ∀ q : rationalHomology j X, ∃ (z : Chain j (HSpace n)) (hx : ChainIn X z)
        (hz : IsCycle z), z.support ⊆ S ∧ supportedClass j X z hx hz = q := by
  classical
  obtain ⟨r, hr, fixed, δ, hδ, tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r, hr.continuous⟩
  obtain ⟨P⟩ := exists_net (W863ProjectiveCompact.smoothProj_compact hX) hδ
  obtain ⟨Q, near⟩ := quantizer P hX.2.1.nonempty
  let centers : ↥P.centers → HSpace n := fun i => i.val
  refine ⟨Fintype.card ↥P.centers, fun j =>
    ⟨templates j centers R, card_templates j centers R, fun q => ?_⟩⟩
  obtain ⟨a, hx, hz, he⟩ := exists_supportedClass X j q
  obtain ⟨N, hN⟩ := W863SmallChains.eventually_diameter a (half_pos hδ)
  obtain ⟨inside, cycle, b, in_b, boundary_b⟩ := iterate_representative N a hx hz
  obtain ⟨z, hXz, hcz, support, same⟩ :=
    represent centers Q R fixed near tube _ inside cycle (hN N le_rfl)
  exact ⟨z, hXz, hcz, support, same.trans ((class_eq_of_boundary hx inside hz cycle b in_b boundary_b).symm.trans he)⟩

theorem finite {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (j : ℕ) :
    FiniteDimensional ℚ (rationalHomology j X) := by
  obtain ⟨m, h⟩ := uniform_templates hX
  obtain ⟨S, _, spans⟩ := h j
  exact W863FiniteRepresentatives.finite j X S spans

/-- The same m works simultaneously in every degree. -/
theorem betti_bound {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ m : ℕ, ∀ j : ℕ, Module.finrank ℚ (rationalHomology j X) ≤ m ^ (j+1) := by
  classical
  obtain ⟨m, h⟩ := uniform_templates hX
  refine ⟨m, fun j => ?_⟩
  obtain ⟨S, size, spans⟩ := h j
  have inj := W863FiniteRepresentatives.coordinates_injective j X S
  letI : FiniteDimensional ℚ (W863FiniteRepresentatives.modelCycles j X S) :=
    FiniteDimensional.of_injective _ inj
  have onto := W863FiniteRepresentatives.surjective_of_representatives j X S spans
  calc
    _ ≤ Module.finrank ℚ (W863FiniteRepresentatives.modelCycles j X S) :=
      LinearMap.finrank_le_finrank_of_surjective onto
    _ ≤ Module.finrank ℚ (↥S → ℚ) := LinearMap.finrank_le_finrank_of_injective inj
    _ = S.card := by rw [Module.finrank_pi, Fintype.card_coe]
    _ ≤ _ := size

end W863ProjectiveBetti
