import W863OrdinaryPeriods
import W863HomologySeparation

/-! The precise registered statement in ordinary rational singular homology.
The obstruction uses exactly the registered off-diagonal test forms. Its
geometric target still asks for one small algebraic supporting subset of X. -/

namespace W863OrdinaryHodge

open OMA.S_wp_hodge_conjecture
open W863SingularClasses W863SingularInclusion W863HomologyImage
open W863SmoothSupport W863SmoothComparison W863OrdinaryPeriods

variable {n d : ℕ} {X : Set (HSpace n)}

/-- All ordinary classes have smooth representatives supported on the specified
X, including in degree zero. No representative is requested on a smooth model
of a different space. -/
theorem exists_smooth_representative (hX : SmoothProj n d X) (j : ℕ) (z : rationalHomology j X) :
    ∃ (c : Chain j (HSpace n)) (hx : ChainIn X c), IsSmoothChain c ∧
      ∃ hc : IsCycle c, supportedClass j X c hx hc = z := by
  obtain ⟨q, hq⟩ := (W863GlobalSmoothing.equivalence hX j).surjective z
  obtain ⟨c, rfl⟩ := (smoothBoundaries j X).mkQ_surjective q
  obtain ⟨⟨hx, hs⟩, hc⟩ := (mem_smoothCycles j X c.val).mp c.property
  refine ⟨c.val, hx, hs, hc, ?_⟩
  change comparison j X ((smoothBoundaries j X).mkQ c) = z at hq
  rw [comparison_mk, cycleToHomology_eq_supportedClass] at hq
  exact hq

/-- Rational subspace cut out by all descended off-diagonal periods. -/
noncomputable def diagonal (hX : SmoothProj n d X) (k : ℕ) : Submodule ℚ (rationalHomology (2*k) X) where
  carrier := {z | ∀ (ω : AmbientForm (HSpace n) (2*k)) (ht : OffDiagonalTest X d k ω),
    ordinaryPeriod hX ht z = 0}
  zero_mem' := fun _ ht => map_zero (ordinaryPeriod hX ht)
  add_mem' := by
    intro a b ha hb ω ht
    rw [map_add, ha ω ht, hb ω ht, add_zero]
  smul_mem' := by
    intro q a ha ω ht
    rw [map_smul, ha ω ht, smul_zero]

theorem mem_diagonal (hX : SmoothProj n d X) (k : ℕ) (z : rationalHomology (2*k) X) :
    z ∈ diagonal hX k ↔ ∀ (ω : AmbientForm (HSpace n) (2*k)) (ht : OffDiagonalTest X d k ω),
      ordinaryPeriod hX ht z = 0 := Iff.rfl

theorem supportedClass_mem_diagonal_iff (hX : SmoothProj n d X) (k : ℕ)
    (c : Chain (2*k) (HSpace n)) (hx : ChainIn X c) (hs : IsSmoothChain c) (hc : IsCycle c) :
    supportedClass (2*k) X c hx hc ∈ diagonal hX k ↔
      ∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω c = 0 := by
  rw [mem_diagonal]
  constructor
  · intro h ω ht
    exact (ordinaryPeriod_supportedClass hX ht c hx hs hc).symm.trans (h ω ht)
  · intro h ω ht
    exact (ordinaryPeriod_supportedClass hX ht c hx hs hc).trans (h ω ht)

/-- The degreewise geometric claim is equivalent for chains and for ordinary
homology classes, with the same dimension bound k on every admissible Y. -/
theorem degree_iff (hX : SmoothProj n d X) (k : ℕ) :
    (∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
      (∀ ω : AmbientForm (HSpace n) (2*k), OffDiagonalTest X d k ω → period ω c = 0) →
      ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
        ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c-a) ↔
    ∀ z : rationalHomology (2*k) X, z ∈ diagonal hX k →
      ∃ (Y : Set (HSpace n)) (h : Y ⊆ X), SmallSupport n k Y ∧
        z ∈ LinearMap.range (homologyInclusion (2*k) h).hom := by
  constructor
  · intro claim z hz
    obtain ⟨c, hx, hs, hc, rfl⟩ := exists_smooth_representative hX (2*k) z
    exact (target_conclusion_iff_image k X c hx hc).mp (claim c hx hs hc
      ((supportedClass_mem_diagonal_iff hX k c hx hs hc).mp hz))
  · intro claim c hx hs hc periods
    exact (target_conclusion_iff_image k X c hx hc).mpr (claim _
      ((supportedClass_mem_diagonal_iff hX k c hx hs hc).mpr periods))

/-- An equivalence, not a proof of the Hodge conjecture. In both directions the
objects, dimensions, off-diagonal hypotheses, and inclusion maps are retained. -/
theorem registered_iff :
    (type_of% @OMA.S_wp_hodge_conjecture.main) ↔
      ∀ (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X),
        ∀ k : ℕ, k ≤ d → ∀ z : rationalHomology (2*k) X, z ∈ diagonal hX k →
          ∃ (Y : Set (HSpace n)) (h : Y ⊆ X), SmallSupport n k Y ∧
            z ∈ LinearMap.range (homologyInclusion (2*k) h).hom := by
  constructor
  · intro claim n d X hX k hk
    exact (degree_iff hX k).mp (claim n d X hX k hk)
  · intro claim n d X hX k hk
    exact (degree_iff hX k).mpr (claim n d X hX k hk)

/-- Equivalent inclusion of two rational submodules of ordinary homology.
Membership of the target means support on one admissible Y, even for sums. -/
theorem registered_iff_inclusion :
    (type_of% @OMA.S_wp_hodge_conjecture.main) ↔
      ∀ (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X),
        ∀ k : ℕ, k ≤ d → diagonal hX k ≤ W863HomologySeparation.carried k X := by
  constructor
  · intro claim n d X hX k hk z hz
    exact (W863HomologySeparation.mem_carried k X z).mpr
      ((registered_iff.mp claim) n d X hX k hk z hz)
  · intro claim
    apply registered_iff.mpr
    intro n d X hX k hk z hz
    exact (W863HomologySeparation.mem_carried k X z).mp (claim n d X hX k hk hz)

end W863OrdinaryHodge
