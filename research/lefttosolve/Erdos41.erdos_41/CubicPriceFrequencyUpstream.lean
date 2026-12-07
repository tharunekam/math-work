import CubicObstruction
import StructuralUpstream
import CubicPriceDiagonal

namespace Erdos41.CubicPriceFrequency

theorem root_iff_no_cubic_bound :
    (type_of% @Erdos41.erdos_41) ↔ NoCubicBound := by
  classical
  rw [PrefixSearch.root_iff_finite_deadline_obstruction]
  constructor
  · intro finiteObstruction a row D
    by_contra! bounded
    obtain ⟨n,impossible⟩ := finiteObstruction D
    apply impossible
    apply (PrefixSearch.infinite_iff_all_prefixes _).mp _ n
    have rising : StrictMono a := by intro i j h; exact row.1 i j h
    exact ⟨a,rising,bounded,
      (Erdos41.list_B3_iff_upstream (fun x => ∃i,a i=x)).mp row.2⟩
  · intro noBound D
    by_contra! allPrefixes
    obtain ⟨a,rising,bounded,triple⟩ := (PrefixSearch.infinite_iff_all_prefixes _).mpr allPrefixes
    have row : StrictRow a := ⟨fun _ _ h => rising h,
      (Erdos41.list_B3_iff_upstream (fun x => ∃i,a i=x)).mpr triple⟩
    obtain ⟨i,viol⟩ := noBound a row D
    exact (Nat.not_lt_of_ge (bounded i)) viol

/-- The official liminf statement is equivalent to the unit-upper-density
conclusion at each fixed coefficient, universally over all B₃ rows. -/
theorem root_iff_upper_full :
    (type_of% @Erdos41.erdos_41) ↔ FullUpperProportion :=
  root_iff_no_cubic_bound.trans equivalence

theorem root_iff_diagonal_escape :
    (type_of% @Erdos41.erdos_41) ↔ DiagonalEscape :=
  root_iff_no_cubic_bound.trans diagonal_iff

end Erdos41.CubicPriceFrequency

#print axioms Erdos41.CubicPriceFrequency.root_iff_no_cubic_bound
#print axioms Erdos41.CubicPriceFrequency.root_iff_upper_full
#print axioms Erdos41.CubicPriceFrequency.root_iff_diagonal_escape
