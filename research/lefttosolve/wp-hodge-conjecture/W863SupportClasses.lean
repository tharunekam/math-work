import OMAStatements.S_wp_hodge_conjecture
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Quotient.Defs

/-! Supported representatives for the chain model in the registered Hodge statement. -/

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- The cycle submodule in each degree, including degree zero. -/
noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker

/-- Cycles with representatives supported on `Y` before forming the quotient. -/
noncomputable def supportedCycles (j : ℕ) (Y : Set E) : Submodule ℚ (Chain j E) :=
  supportedChains j Y ⊓ cycles E j

theorem mem_supportedCycles {j : ℕ} (Y : Set E) (c : Chain j E) :
    c ∈ supportedCycles j Y ↔ ChainIn Y c ∧ IsCycle c := by
  rw [supportedCycles, Submodule.mem_inf, mem_supportedChains, mem_cycles]

/-- Boundaries of rational chains supported on `X`. -/
noncomputable def supportedBoundaries (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  (supportedChains (j + 1) X).map (boundary j)

theorem mem_supportedBoundaries {j : ℕ} (X : Set E) (d : Chain j E) :
    d ∈ supportedBoundaries j X ↔
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = d := by
  simp only [supportedBoundaries, Submodule.mem_map, mem_supportedChains]

/-- Classes admitting a cycle on `Y`, with equivalence measured by boundaries in `X`. -/
noncomputable def supportImage (j : ℕ) (X Y : Set E) :
    Submodule ℚ (Chain j E ⧸ supportedBoundaries j X) :=
  (supportedCycles j Y).map (supportedBoundaries j X).mkQ

theorem representative_iff {j : ℕ} (X Y : Set E) (c : Chain j E) :
    (∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j + 1) E, ChainIn X b ∧ boundary j b = c - a) ↔
      (supportedBoundaries j X).mkQ c ∈ supportImage j X Y := by
  change _ ↔ (supportedBoundaries j X).mkQ c ∈
    (supportedCycles j Y).map (supportedBoundaries j X).mkQ
  constructor
  · rintro ⟨a, haY, haCycle, b, hbX, hba⟩
    have hdiff : c - a ∈ supportedBoundaries j X :=
      (mem_supportedBoundaries X (c - a)).mpr ⟨b, hbX, hba⟩
    exact Submodule.mem_map.mpr
      ⟨a, (mem_supportedCycles Y a).mpr ⟨haY, haCycle⟩,
        ((Submodule.Quotient.eq (supportedBoundaries j X)).mpr hdiff).symm⟩
  · intro h
    obtain ⟨a, ha, hclass⟩ := Submodule.mem_map.mp h
    obtain ⟨haY, haCycle⟩ := (mem_supportedCycles Y a).mp ha
    have hdiff : c - a ∈ supportedBoundaries j X :=
      (Submodule.Quotient.eq (supportedBoundaries j X)).mp hclass.symm
    exact ⟨a, haY, haCycle, (mem_supportedBoundaries X (c - a)).mp hdiff⟩

/-- The class criterion for the geometric conclusion of the registered conjecture. -/
theorem target_conclusion_iff {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (c : Chain (2 * k) (HSpace n)) :
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ↔
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      (supportedBoundaries (2 * k) X).mkQ c ∈ supportImage (2 * k) X Y := by
  constructor
  · rintro ⟨Y, hYX, hSmall, h⟩
    exact ⟨Y, hYX, hSmall, (representative_iff X Y c).mp h⟩
  · rintro ⟨Y, hYX, hSmall, h⟩
    exact ⟨Y, hYX, hSmall, (representative_iff X Y c).mpr h⟩

end W863SupportClasses
