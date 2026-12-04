import CatalogDatabase35
import CornerSuffixInputBindingReview

/-!
Conditional composition for the northwest catalog.

Two obligations remain explicit: physical satisfaction of all first 53,840
input clauses, and a concrete refutation of the complete 56,519-clause input.
The exact suffix proof supplies the remaining 2,679 clauses. This module does
not prove either remaining obligation or the full A214294 target.

The database uses zero-based clause indices. DIMACS row k corresponds to
index k - 1; the input interval is [0, 56519), with prefix [0, 53840) and
suffix [53840, 56519). No shift is applied to inputClauses.get.

CatalogRupCore.Clause is the abbreviation Std.Sat.CNF.Clause Nat, and its
Impossible interface uses the very same Clause.eval a = true proposition
as the physical lemmas. No separate clause-truth interpretation is assumed.
-/

open OMA.S_oeis_a214294
open Packing35.PatternNormalizationReview

namespace Packing35.CornerCatalogCompositionReview

/-- The still-missing incidence obligation, stated on the shared extended
    physical assignment. It requires every input prefix row for every legal
    packing and has no missing-pattern or three-hole assumption. -/
def PrefixPhysical : Prop :=
  ∀ (F : Family), IsPacking 35 F →
    ∀ i : Nat, i < 53840 →
      (CornerSuffixInputBindingReview.inputRow i).eval
        (CornerBlockerNumericReview.extendedPhysical F) = true

/-- The generated database and the physical input reader agree at the same
    zero-based index throughout the complete initial clause interval. -/
theorem catalogDB_input (i : Nat) (limit : i < 56519) :
    CatalogRupReview.catalogDB i = CornerSuffixInputBindingReview.inputRow i := by
  simp only [CatalogRupReview.catalogDB, if_pos limit,
    CornerSuffixInputBindingReview.inputRow]

/-- A missing catalog pattern would satisfy every actual input clause.
    The prefix remains an explicit hypothesis; the suffix is proved exactly. -/
theorem all_input_physical (prefix_physical : PrefixPhysical)
    (F : Family) (packing : IsPacking 35 F)
    (three : (CornerBlockerReview.nwHoles F).card = 3)
    (missing : ∀ i : PatternIndex, CornerBlockerReview.nwHoles F ≠ pattern i) :
    ∀ i : Nat, i < 56519 →
      (CatalogRupReview.catalogDB i).eval
        (CornerBlockerNumericReview.extendedPhysical F) = true := by
  intro i limit
  rw [catalogDB_input i limit]
  by_cases hPrefix : i < 53840
  · exact prefix_physical F packing i hPrefix
  · exact CornerSuffixInputBindingReview.suffix_physical F three missing i
      (by omega) limit

/-- Conditional catalog conclusion. Both the full physical prefix and the
    concrete RUP refutation are required arguments, not accepted facts here. -/
theorem nw_pattern_of_three_holes_of_prefix_and_refutation
    (prefix_physical : PrefixPhysical)
    (catalog_refuted : CatalogRupCore.Impossible CatalogRupReview.catalogDB 56519)
    (F : Family) (packing : IsPacking 35 F)
    (three : (CornerBlockerReview.nwHoles F).card = 3) :
    ∃ i : PatternIndex, CornerBlockerReview.nwHoles F = pattern i := by
  classical
  by_contra absent
  have missing : ∀ i : PatternIndex, CornerBlockerReview.nwHoles F ≠ pattern i := by
    intro i same
    exact absent ⟨i, same⟩
  exact catalog_refuted (CornerBlockerNumericReview.extendedPhysical F)
    (all_input_physical prefix_physical F packing three missing)

/-- The same conditional conclusion for the (3,3,3,3) corner-budget case. -/
theorem nw_pattern_of_c3333_of_prefix_and_refutation
    (prefix_physical : PrefixPhysical)
    (catalog_refuted : CatalogRupCore.Impossible CatalogRupReview.catalogDB 56519)
    (F : Family) (packing : IsPacking 35 F)
    (budget : PhysicalSymmetryReview.budgets F = (3,3,3,3)) :
    ∃ i : PatternIndex, CornerBlockerReview.nwHoles F = pattern i := by
  exact nw_pattern_of_three_holes_of_prefix_and_refutation prefix_physical
    catalog_refuted F packing (CornerBlockerReview.c3333_nw_card F budget)

#print axioms catalogDB_input
#print axioms all_input_physical
#print axioms nw_pattern_of_three_holes_of_prefix_and_refutation
#print axioms nw_pattern_of_c3333_of_prefix_and_refutation
end Packing35.CornerCatalogCompositionReview
