import CornerCatalogCompositionReview

/-!
The exact 56,519-row corner input also proves the full small-corner catalog:
every legal northwest region with at most three holes is one of the four
two-hole patterns or one of the 658 three-hole patterns.

This extends the saved blocker semantics rather than strengthening the
refutation premise. The two missing obligations are the same PrefixPhysical
and Impossible catalogDB 56519 premises as in the conditional composition.
No full-board 15-hole refutation or official target result is asserted here.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
open Packing35.PatternNormalizationReview
open Packing35.CornerBlockerReview
open Packing35.CornerSavedBlockerReview
open Packing35.CornerCatalogCompositionReview

namespace Packing35.CornerSmallCatalogReview

/-- A triple blocker is true below capacity unless its triple is the hole set.
    A double blocker is true precisely when its complete two-hole set differs. -/
theorem row_physical_small (a : Nat → Bool) (H : Tile) (inside : H ⊆ region)
    (cap : H.card ≤ 3)
    (missing_triple : ∀ i : PatternIndex, H ≠ pattern i)
    (missing_double : ∀ i : Fin 4, H ≠ doublePattern i)
    (holes : ∀ p ∈ region, a (holeCode p) = decide (p ∈ H))
    (kind : BlockerKind) (c : CNF.Clause Nat)
    (row : c.toFinset = literalSet kind) :
    c.eval a = true := by
  classical
  cases kind with
  | triple i =>
    change c.toFinset = (pattern i).image (fun p => (holeCode p, false)) at row
    have size := pattern_card i
    have absent : ¬ pattern i ⊆ H := by
      intro sub
      exact (Ne.symm (missing_triple i))
        (Finset.eq_of_subset_of_card_le sub (by omega))
    simp only [Finset.subset_iff, not_forall] at absent
    obtain ⟨p, hp, hn⟩ := absent
    have literal : (holeCode p, false) ∈ c.toFinset := by
      rw [row]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    apply List.any_eq_true.mpr
    refine ⟨(holeCode p, false), ?_, ?_⟩
    · simpa only [List.mem_toFinset] using literal
    · simp [holes p (pattern_inside i hp), hn]
  | double i =>
    change c.toFinset =
      (doublePattern i).image (fun p => (holeCode p, false)) ∪
      (region \ doublePattern i).image (fun p => (holeCode p, true)) at row
    by_cases forward : doublePattern i ⊆ H
    · have absent : ¬ H ⊆ doublePattern i := by
        intro reverse
        exact missing_double i (Finset.Subset.antisymm reverse forward)
      simp only [Finset.subset_iff, not_forall] at absent
      obtain ⟨p, hp, hn⟩ := absent
      have literal : (holeCode p, true) ∈ c.toFinset := by
        rw [row]
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨inside hp, hn⟩, rfl⟩
      apply List.any_eq_true.mpr
      refine ⟨(holeCode p, true), ?_, ?_⟩
      · simpa only [List.mem_toFinset] using literal
      · simp [holes p (inside hp), hp]
    · simp only [Finset.subset_iff, not_forall] at forward
      obtain ⟨p, hp, hn⟩ := forward
      have literal : (holeCode p, false) ∈ c.toFinset := by
        rw [row]
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      apply List.any_eq_true.mpr
      refine ⟨(holeCode p, false), ?_, ?_⟩
      · simpa only [List.mem_toFinset] using literal
      · simp [holes p (doublePattern_inside i hp), hn]

/-- The accepted exact saved-row certificate is reused without another table
    computation or an assumption that the saved formula is satisfied. -/
theorem saved_blockers_small (a : Nat → Bool) (H : Tile) (inside : H ⊆ region)
    (cap : H.card ≤ 3)
    (missing_triple : ∀ i : PatternIndex, H ≠ pattern i)
    (missing_double : ∀ i : Fin 4, H ≠ doublePattern i)
    (holes : ∀ p ∈ region, a (holeCode p) = decide (p ∈ H)) :
    savedBlockerFormula.eval a = true := by
  change savedRows.all (fun c => c.eval a) = true
  apply Array.all_eq_true.mpr
  intro index bounded
  have small : index < 662 := by simpa only [savedRows_size] using bounded
  have row : (savedRows[index]'bounded).toFinset = literalSet (savedKinds[index]!) := by
    simpa only [getElem!_pos savedRows index bounded] using saved_rows_match ⟨index, small⟩
  exact row_physical_small a H inside cap missing_triple missing_double holes
    (savedKinds[index]!) (savedRows[index]'bounded) row

theorem counter_row_small (F : Family) (cap : (CornerBlockerReview.nwHoles F).card ≤ 3)
    (j : Nat) (limit : j < 2017) :
    (CornerSuffixInputBindingReview.inputRow (53840+j)).eval
      (CornerBlockerNumericReview.extendedPhysical F) = true := by
  apply CornerSuffixInputBindingReview.row_from_formula
    CornerCounterReview.savedCounterFormula 53840 j
    (CatalogRupCore.scan_at CornerSuffixInputBindingReview.counter_binding_all
      (Nat.zero_le j) (by simpa using limit))
  have encoded_cap : (CornerBlockerNumericReview.encodedHoles F).card ≤ 3 := by
    simpa only [CornerBlockerNumericReview.encoded_card] using cap
  exact CornerCounterReview.saved_counter_physical
    (CornerIncidenceReview.physical F) (CornerBlockerNumericReview.encodedHoles F)
    encoded_cap (CornerBlockerNumericReview.physical_holes F)

theorem blocker_formula_small (F : Family)
    (cap : (CornerBlockerReview.nwHoles F).card ≤ 3)
    (missing_triple : ∀ i : PatternIndex, CornerBlockerReview.nwHoles F ≠ pattern i)
    (missing_double : ∀ i : Fin 4, CornerBlockerReview.nwHoles F ≠ doublePattern i) :
    savedBlockerFormula.eval (CornerBlockerNumericReview.extendedPhysical F) = true := by
  apply saved_blockers_small
    (CornerBlockerNumericReview.extendedPhysical F) (CornerBlockerReview.nwHoles F)
    (CornerBlockerReview.nw_inside F) cap missing_triple missing_double
  intro p inside
  simpa only [holeCode, CornerBlockerNumericReview.holeId,
    CornerBlockerNumericReview.rank, holeValue, Nat.add_assoc]
    using CornerBlockerNumericReview.extended_on_region F p inside

theorem blocker_row_small (F : Family)
    (cap : (CornerBlockerReview.nwHoles F).card ≤ 3)
    (missing_triple : ∀ i : PatternIndex, CornerBlockerReview.nwHoles F ≠ pattern i)
    (missing_double : ∀ i : Fin 4, CornerBlockerReview.nwHoles F ≠ doublePattern i)
    (j : Nat) (limit : j < 662) :
    (CornerSuffixInputBindingReview.inputRow (55857+j)).eval
      (CornerBlockerNumericReview.extendedPhysical F) = true := by
  exact CornerSuffixInputBindingReview.row_from_formula savedBlockerFormula 55857 j
    (CatalogRupCore.scan_at CornerSuffixInputBindingReview.blocker_binding_all
      (Nat.zero_le j) (by simpa using limit))
    (CornerBlockerNumericReview.extendedPhysical F)
    (blocker_formula_small F cap missing_triple missing_double)

theorem suffix_small (F : Family)
    (cap : (CornerBlockerReview.nwHoles F).card ≤ 3)
    (missing_triple : ∀ i : PatternIndex, CornerBlockerReview.nwHoles F ≠ pattern i)
    (missing_double : ∀ i : Fin 4, CornerBlockerReview.nwHoles F ≠ doublePattern i)
    (i : Nat) (lower : 53840 ≤ i) (upper : i < 56519) :
    (CornerSuffixInputBindingReview.inputRow i).eval
      (CornerBlockerNumericReview.extendedPhysical F) = true := by
  by_cases counter : i < 55857
  · have eq : 53840+(i-53840) = i := by omega
    simpa only [eq] using counter_row_small F cap (i-53840) (by omega)
  · have eq : 55857+(i-55857) = i := by omega
    simpa only [eq] using blocker_row_small F cap missing_triple missing_double
      (i-55857) (by omega)

/-- A small missing catalog entry gives the same numeric model of every actual
    row, retaining the independent physical-prefix obligation. -/
theorem all_input_small (prefix_physical : PrefixPhysical)
    (F : Family) (packing : IsPacking 35 F)
    (cap : (CornerBlockerReview.nwHoles F).card ≤ 3)
    (missing_triple : ∀ i : PatternIndex, CornerBlockerReview.nwHoles F ≠ pattern i)
    (missing_double : ∀ i : Fin 4, CornerBlockerReview.nwHoles F ≠ doublePattern i) :
    ∀ i : Nat, i < 56519 →
      (CatalogRupReview.catalogDB i).eval
        (CornerBlockerNumericReview.extendedPhysical F) = true := by
  intro i limit
  rw [catalogDB_input i limit]
  by_cases hPrefix : i < 53840
  · exact prefix_physical F packing i hPrefix
  · exact suffix_small F cap missing_triple missing_double i (by omega) limit

/-- Conditional classification into the four two-hole and 658 three-hole
    patterns. The catalog refutation remains an explicit argument. -/
theorem nw_catalog_of_at_most_three
    (prefix_physical : PrefixPhysical)
    (catalog_refuted : CatalogRupCore.Impossible CatalogRupReview.catalogDB 56519)
    (F : Family) (packing : IsPacking 35 F)
    (cap : (CornerBlockerReview.nwHoles F).card ≤ 3) :
    (∃ i : Fin 4, CornerBlockerReview.nwHoles F = doublePattern i) ∨
      (∃ i : PatternIndex, CornerBlockerReview.nwHoles F = pattern i) := by
  classical
  by_contra absent
  have missing_triple :
      ∀ i : PatternIndex, CornerBlockerReview.nwHoles F ≠ pattern i := by
    intro i same
    exact absent (Or.inr ⟨i, same⟩)
  have missing_double :
      ∀ i : Fin 4, CornerBlockerReview.nwHoles F ≠ doublePattern i := by
    intro i same
    exact absent (Or.inl ⟨i, same⟩)
  exact catalog_refuted (CornerBlockerNumericReview.extendedPhysical F)
    (all_input_small prefix_physical F packing cap missing_triple missing_double)

/-- No legal northwest corner can have zero or one hole once the same two
    independent catalog obligations have been discharged. -/
theorem nw_at_least_two
    (prefix_physical : PrefixPhysical)
    (catalog_refuted : CatalogRupCore.Impossible CatalogRupReview.catalogDB 56519)
    (F : Family) (packing : IsPacking 35 F) :
    2 ≤ (CornerBlockerReview.nwHoles F).card := by
  classical
  by_contra small
  have cap : (CornerBlockerReview.nwHoles F).card ≤ 3 := by omega
  rcases nw_catalog_of_at_most_three prefix_physical catalog_refuted F packing cap with
      ⟨i, same⟩ | ⟨i, same⟩
  · have count := (congrArg Finset.card same).trans (doublePattern_card i)
    omega
  · have count := (congrArg Finset.card same).trans (pattern_card i)
    omega

/-- Whole-board symmetries transport the northwest lower bound to all corners.
    No symmetry of the original packing is assumed. -/
theorem every_corner_at_least_two
    (prefix_physical : PrefixPhysical)
    (catalog_refuted : CatalogRupCore.Impossible CatalogRupReview.catalogDB 56519)
    (F : Family) (packing : IsPacking 35 F) (south east : Bool) :
    2 ≤ PhysicalSymmetryReview.regionBudget
      (PhysicalSymmetryReview.corner south east) F := by
  have lower (G : Family) (legal : IsPacking 35 G) :
      2 ≤ PhysicalSymmetryReview.regionBudget
        (PhysicalSymmetryReview.corner false false) G :=
    nw_at_least_two prefix_physical catalog_refuted G legal
  cases south <;> cases east
  · exact lower F packing
  · have h := lower
      (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.reflectCell
        (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F))
      (PhysicalSymmetryReview.reflect_isPacking
        (PhysicalSymmetryReview.transpose_isPacking packing))
    simpa only [PhysicalSymmetryReview.reflect_cornerBudget,
      PhysicalSymmetryReview.transpose_cornerBudget] using h
  · have h := lower
      (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.reflectCell F)
      (PhysicalSymmetryReview.reflect_isPacking packing)
    simpa only [PhysicalSymmetryReview.reflect_cornerBudget] using h
  · have h := lower
      (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.reflectCell
        (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell
          (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.reflectCell F)))
      (PhysicalSymmetryReview.reflect_isPacking
        (PhysicalSymmetryReview.transpose_isPacking
          (PhysicalSymmetryReview.reflect_isPacking packing)))
    simpa only [PhysicalSymmetryReview.reflect_cornerBudget,
      PhysicalSymmetryReview.transpose_cornerBudget] using h

#print axioms row_physical_small
#print axioms saved_blockers_small
#print axioms counter_row_small
#print axioms blocker_formula_small
#print axioms blocker_row_small
#print axioms suffix_small
#print axioms all_input_small
#print axioms nw_catalog_of_at_most_three
#print axioms nw_at_least_two
#print axioms every_corner_at_least_two
end Packing35.CornerSmallCatalogReview
