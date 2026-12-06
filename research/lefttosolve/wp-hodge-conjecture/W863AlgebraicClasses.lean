import W863SupportClasses
import W863CertifiedSupports

/-! Classes represented on an algebraic support of the prescribed dimension form
a rational submodule of the registered chain quotient. -/

namespace W863AlgebraicClasses

open OMA.S_wp_hodge_conjecture
open W863SupportClasses

theorem supportedCycles_mono {E : Type*} [TopologicalSpace E] {A B : Set E}
    (j : ℕ) (h : A ⊆ B) : supportedCycles j A ≤ supportedCycles j B := by
  intro a ha
  obtain ⟨hs, hc⟩ := (mem_supportedCycles A a).mp ha
  exact (mem_supportedCycles B a).mpr ⟨fun f hf t => h (hs f hf t), hc⟩

theorem supportImage_mono {E : Type*} [TopologicalSpace E] {A B : Set E}
    (j : ℕ) (X : Set E) (h : A ⊆ B) : supportImage j X A ≤ supportImage j X B := by
  intro q hq
  change q ∈ (supportedCycles j A).map (supportedBoundaries j X).mkQ at hq
  change q ∈ (supportedCycles j B).map (supportedBoundaries j X).mkQ
  obtain ⟨a, ha, eq⟩ := Submodule.mem_map.mp hq
  exact Submodule.mem_map.mpr ⟨a, supportedCycles_mono j h ha, eq⟩

abbrev AdmissibleSupport {n : ℕ} (k : ℕ) (X : Set (HSpace n)) :=
  {Y : Set (HSpace n) // Y ⊆ X ∧ SmallSupport n k Y}

/-- The common upper bound for two supports is their set union. -/
theorem supportImages_directed {n : ℕ} (k : ℕ) (X : Set (HSpace n)) :
    Directed (· ≤ ·) (fun Y : AdmissibleSupport k X => supportImage (2 * k) X Y.val) := by
  intro A B
  let U : AdmissibleSupport k X := ⟨A.val ∪ B.val, Set.union_subset A.property.1 B.property.1,
    W863CertifiedSupports.smallSupport_union A.property.2 B.property.2⟩
  exact ⟨U, supportImage_mono (2 * k) X Set.subset_union_left,
    supportImage_mono (2 * k) X Set.subset_union_right⟩

private theorem empty_small (n k : ℕ) : SmallSupport n k ∅ := by
  refine ⟨OMA.R_wp_hodge_conjecture_R1.projAlg_empty n, fun _ _ => 0, ?_⟩
  intro z hz h
  exact h.elim

/-- Membership retains a single support and uses boundaries supported on the given X. -/
noncomputable def algebraicClasses {n : ℕ} (k : ℕ) (X : Set (HSpace n)) :
    Submodule ℚ (Chain (2 * k) (HSpace n) ⧸ supportedBoundaries (2 * k) X) where
  carrier := {q | ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    q ∈ supportImage (2 * k) X Y}
  zero_mem' := ⟨∅, Set.empty_subset _, empty_small n k, (supportImage (2 * k) X ∅).zero_mem⟩
  add_mem' := by
    rintro a b ⟨A, hAX, hA, ha⟩ ⟨B, hBX, hB, hb⟩
    refine ⟨A ∪ B, Set.union_subset hAX hBX, W863CertifiedSupports.smallSupport_union hA hB, ?_⟩
    exact (supportImage (2 * k) X (A ∪ B)).add_mem
      (supportImage_mono (2 * k) X Set.subset_union_left ha)
      (supportImage_mono (2 * k) X Set.subset_union_right hb)
  smul_mem' := by
    rintro r a ⟨A, hAX, hA, ha⟩
    exact ⟨A, hAX, hA, (supportImage (2 * k) X A).smul_mem r ha⟩

theorem mem_algebraicClasses {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (q : Chain (2 * k) (HSpace n) ⧸ supportedBoundaries (2 * k) X) :
    q ∈ algebraicClasses k X ↔ ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      q ∈ supportImage (2 * k) X Y := Iff.rfl

/-- The directed union is also the supremum in the lattice of rational submodules. -/
theorem algebraicClasses_eq_iSup {n : ℕ} (k : ℕ) (X : Set (HSpace n)) :
    algebraicClasses k X = ⨆ Y : AdmissibleSupport k X, supportImage (2 * k) X Y.val := by
  apply le_antisymm
  · rintro q ⟨Y, hYX, hs, hq⟩
    let i : AdmissibleSupport k X := ⟨Y, hYX, hs⟩
    exact (le_iSup (fun Z : AdmissibleSupport k X => supportImage (2 * k) X Z.val) i) hq
  · apply iSup_le
    intro Y q hq
    exact ⟨Y.val, Y.property.1, Y.property.2, hq⟩

/-- The existential conclusion in the registered statement is exactly this class membership. -/
theorem target_iff_mem_algebraicClasses {n : ℕ} (k : ℕ) (X : Set (HSpace n))
    (c : Chain (2 * k) (HSpace n)) :
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) ↔
      (supportedBoundaries (2 * k) X).mkQ c ∈ algebraicClasses k X :=
  (target_conclusion_iff k X c).trans (mem_algebraicClasses k X _).symm

end W863AlgebraicClasses
