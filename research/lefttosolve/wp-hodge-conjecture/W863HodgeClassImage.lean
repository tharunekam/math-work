import W863AlgebraicClasses
import W863Periods

/-! The registered Hodge question as an inclusion of rational submodules.
The period functionals act on smooth chain representatives before passage to the quotient. -/

namespace W863HodgeClassImage

open OMA.S_wp_hodge_conjecture
open W863SupportClasses W863AlgebraicClasses W863Periods

noncomputable def smoothChains (n j : ℕ) : Submodule ℚ (Chain j (HSpace n)) :=
  Finsupp.supported ℚ ℚ {s : Simplex j (HSpace n) | IsSmoothSimplex s}

theorem mem_smoothChains {n j : ℕ} (c : Chain j (HSpace n)) :
    c ∈ smoothChains n j ↔ IsSmoothChain c := by
  change ((↑c.support : Set (Simplex j (HSpace n))) ⊆
    {s : Simplex j (HSpace n) | IsSmoothSimplex s}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- All the hypotheses on a single chain in the registered statement. -/
noncomputable def testedCycles {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) :
    Submodule ℚ (Chain (2 * k) (HSpace n)) :=
  (supportedCycles (2 * k) X ⊓ smoothChains n (2 * k)) ⊓ diagonalPeriods X d k

theorem mem_testedCycles_iff {n : ℕ} (X : Set (HSpace n)) (d k : ℕ)
    (c : Chain (2 * k) (HSpace n)) :
    c ∈ testedCycles X d k ↔ ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0 := by
  simp only [testedCycles, Submodule.mem_inf, mem_supportedCycles, mem_smoothChains,
    mem_diagonalPeriods_iff]
  constructor
  · rintro ⟨⟨⟨hx, hc⟩, hs⟩, hp⟩
    exact ⟨hx, hs, hc, hp⟩
  · rintro ⟨hx, hs, hc, hp⟩
    exact ⟨⟨⟨hx, hc⟩, hs⟩, hp⟩

/-- Quotient classes that admit a smooth supported cycle passing the period tests. -/
noncomputable def testedClassImage {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) :
    Submodule ℚ (Chain (2 * k) (HSpace n) ⧸ supportedBoundaries (2 * k) X) :=
  (testedCycles X d k).map (supportedBoundaries (2 * k) X).mkQ

theorem image_le_iff {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) :
    testedClassImage X d k ≤ algebraicClasses k X ↔
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
        ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
          ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
            ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  constructor
  · intro sub c hx hs hc hp
    apply (target_iff_mem_algebraicClasses k X c).mpr
    apply sub
    exact Submodule.mem_map.mpr ⟨c, (mem_testedCycles_iff X d k c).mpr ⟨hx, hs, hc, hp⟩, rfl⟩
  · intro solve q hq
    change q ∈ (testedCycles X d k).map (supportedBoundaries (2 * k) X).mkQ at hq
    obtain ⟨c, h, rfl⟩ := Submodule.mem_map.mp hq
    obtain ⟨hx, hs, hc, hp⟩ := (mem_testedCycles_iff X d k c).mp h
    exact (target_iff_mem_algebraicClasses k X c).mp (solve c hx hs hc hp)

/-- The exact registered proposition is equivalent to this family of submodule inclusions. -/
theorem registered_iff_class_inclusion :
    (type_of% @OMA.S_wp_hodge_conjecture.main) ↔
      ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
        ∀ k : ℕ, k ≤ d → testedClassImage X d k ≤ algebraicClasses k X := by
  constructor
  · intro h n d X hX k hk
    exact (image_le_iff X d k).mpr (h n d X hX k hk)
  · intro h n d X hX k hk
    exact (image_le_iff X d k).mp (h n d X hX k hk)

end W863HodgeClassImage
