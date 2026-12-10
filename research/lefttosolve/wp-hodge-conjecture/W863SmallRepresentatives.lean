import W863FiniteRepresentatives
import W863OrdinaryRounding
import W863PrismSupport

/-! Ordinary homology classes carried by finite vertex templates. -/

namespace W863SmallRepresentatives

open OMA.S_wp_hodge_conjecture
open W863SingularHomology W863SingularClasses W863SubtypeChains W863HomologyImage
open W863VertexRounding W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

/-- A boundary supported in X identifies ordinary homology classes of ambient
cycles. Both sides of the equality are taken in the subspace X. -/
omit [NormedSpace ℝ E] in
theorem class_eq_of_boundary {c a : Chain j E} (hx : ChainIn X c) (ha : ChainIn X a)
    (hz : IsCycle c) (hza : IsCycle a) (P : Chain (j+1) E) (hp : ChainIn X P)
    (eqn : boundary j P = c - a) :
    supportedClass j X c hx hz = supportedClass j X a ha hza := by
  unfold supportedClass
  apply (singularClass_eq_iff _ _ _ _ _).mpr
  refine ⟨liftChain (j+1) X P hp, includeChains_injective j X ?_⟩
  calc
    includeChains j X (boundary j (liftChain (j+1) X P hp)) =
        boundary j (includeChains (j+1) X (liftChain (j+1) X P hp)) :=
      (DFunLike.congr_fun (boundary_includeChains j X) _).symm
    _ = c - a := by rw [include_liftChain, eqn]
    _ = includeChains j X (liftChain j X c hx - liftChain j X a ha) := by
      rw [map_sub, include_liftChain, include_liftChain]

theorem represent {ι : Type} [Fintype ι] (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    ∃ (z : Chain j E) (hXz : ChainIn X z) (hcz : IsCycle z),
      z.support ⊆ templates j c R ∧ supportedClass j X z hXz hcz = supportedClass j X a hx hz := by
  obtain ⟨inside, cycle, b, in_b, boundary_b⟩ := rounded_filling c Q R fixed near tube a hx hz small
  refine ⟨rounded c Q R j a, inside, cycle, ?_, (class_eq_of_boundary hx inside hz cycle b in_b boundary_b).symm⟩
  intro t ht
  obtain ⟨s, _, rfl⟩ := rounded_preimage c Q R a t ht
  exact mem_templates c Q R s

end W863SmallRepresentatives
