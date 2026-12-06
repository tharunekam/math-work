import W863SupportClasses
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-! # Rational cochain obstructions to a fixed algebraic support -/

namespace W863SupportSeparation

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

/-- Chains represented by a cycle in Y, up to a boundary inside X. -/
noncomputable def representable (j : ℕ) (X Y : Set E) : Submodule ℚ (Chain j E) :=
  supportedCycles j Y ⊔ supportedBoundaries j X

theorem mem_representable {j : ℕ} (X Y : Set E) (c : Chain j E) :
    c ∈ representable j X Y ↔
      ∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = c - a := by
  change c ∈ supportedCycles j Y ⊔ supportedBoundaries j X ↔ _
  constructor
  · intro h
    obtain ⟨a, ha, e, he, sum_eq⟩ := Submodule.mem_sup.mp h
    obtain ⟨b, hb, b_eq⟩ := (mem_supportedBoundaries X e).mp he
    obtain ⟨haY, haCycle⟩ := (mem_supportedCycles Y a).mp ha
    refine ⟨a, haY, haCycle, b, hb, ?_⟩
    rw [b_eq, ← sum_eq]
    abel
  · rintro ⟨a, haY, haCycle, b, hb, b_eq⟩
    refine Submodule.mem_sup.mpr ⟨a, (mem_supportedCycles Y a).mpr ⟨haY, haCycle⟩,
      c - a, (mem_supportedBoundaries X (c-a)).mpr ⟨b, hb, b_eq⟩, ?_⟩
    abel

/-- An exact obstruction for a fixed support. The separating rational cochain is
normalized on the given chain and kills every boundary in X and every cycle in Y. -/
theorem not_representable_iff {j : ℕ} (X Y : Set E) (c : Chain j E) :
    c ∉ representable j X Y ↔
      ∃ f : Chain j E →ₗ[ℚ] ℚ, f c = 1 ∧
        (∀ b : Chain (j+1) E, ChainIn X b → f (boundary j b) = 0) ∧
        (∀ a : Chain j E, ChainIn Y a → IsCycle a → f a = 0) := by
  constructor
  · intro h
    obtain ⟨g, nonzero, vanishes⟩ := Submodule.exists_le_ker_of_notMem h
    let f : Chain j E →ₗ[ℚ] ℚ := (g c)⁻¹ • g
    have scale (z : Chain j E) : f z = (g c)⁻¹ * g z := rfl
    refine ⟨f, (scale c).trans (inv_mul_cancel₀ nonzero), ?_, ?_⟩
    · intro b hb
      have mem : boundary j b ∈ supportedBoundaries j X :=
        (mem_supportedBoundaries X _).mpr ⟨b, hb, rfl⟩
      have hz : g (boundary j b) = 0 := vanishes (show boundary j b ∈ representable j X Y from
        (le_sup_right : supportedBoundaries j X ≤ supportedCycles j Y ⊔ _) mem)
      rw [scale, hz, mul_zero]
    · intro a ha cycle
      have mem := (mem_supportedCycles Y a).mpr ⟨ha, cycle⟩
      have hz : g a = 0 := vanishes (show a ∈ representable j X Y from
        (le_sup_left : supportedCycles j Y ≤ _ ⊔ supportedBoundaries j X) mem)
      rw [scale, hz, mul_zero]
  · rintro ⟨f, detected, bounds, cycles⟩ hc
    obtain ⟨a, ha, hz, b, hb, bd⟩ := (mem_representable X Y c).mp hc
    have contradiction := bounds b hb
    rw [bd, map_sub, detected, cycles a ha hz, sub_zero] at contradiction
    exact one_ne_zero contradiction

/-- Failure of the registered geometric conclusion gives a potentially different
separating cochain for each admissible algebraic support. -/
theorem no_algebraic_representative_iff {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (c : Chain (2 * k) (HSpace n)) :
    (¬ ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c - a) ↔
    ∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n k Y →
      ∃ f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, f c = 1 ∧
        (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → f (boundary (2*k) b) = 0) ∧
        (∀ a : Chain (2*k) (HSpace n), ChainIn Y a → IsCycle a → f a = 0) := by
  constructor
  · intro h Y hYX hSmall
    apply (not_representable_iff X Y c).mp
    exact fun hc => h ⟨Y, hYX, hSmall, (mem_representable X Y c).mp hc⟩
  · rintro h ⟨Y, hYX, hSmall, rep⟩
    exact (not_representable_iff X Y c).mpr (h Y hYX hSmall)
      ((mem_representable X Y c).mpr rep)

end W863SupportSeparation
