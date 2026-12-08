import DiagonalReflection
import ResidueTwoFilter
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal

private theorem no_normalized {n : Nat} (large : 41≤n) (side : n%6=2)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (top : (zoneHoles n (BoardHoles n F) .nw).card=3) : False := by
  have ⟨diagonal,north,east,south,west⟩ := opposite_triples (by omega) pack each total (by omega) (by omega)
  have ⟨nw3,ne2,se3,sw2⟩ := diagonal.resolve_right (by rintro ⟨h,_⟩; omega)
  obtain ⟨a,av,A⟩ := indexed_triple (by omega) pack false false (each false false) nw3
  obtain ⟨t,tv,T⟩ := indexed_triple (by omega) pack true true (each true true) se3
  obtain ⟨b,bv,B⟩ := classified_corner (by omega) pack false true (each false true) ne2
  obtain ⟨c,cv,C⟩ := classified_corner (by omega) pack true false (each true false) sw2
  apply no_residue_two side av bv cv tv
  · simpa only [nw,Bool.and_eq_true_iff] using corner_flags large av cv bv pack false false A C B west north
  · simpa only [se,Bool.and_eq_true_iff] using corner_flags large tv bv cv pack true true T B C east south

/-- On sides congruent to two modulo six the four depth-five edge projections
alone rule out ten holes in the registered problem. -/
theorem registered_ten_mod_two : ∀ n≥41, n%6=2 → ConstrainedExcluded n 10 := by
  intro n large side F pack total each _
  obtain ⟨orientation,_⟩ := opposite_triples (by omega) pack each total (by omega) (by omega)
  rcases orientation with ⟨nw,_,_,_⟩ | ⟨_,ne,_,_⟩
  · exact no_normalized large side pack total each nw
  · obtain ⟨size,corners,zones⟩ := mirror_holes (by omega) F
    exact no_normalized large side (framed_packing false true pack) (size.trans total)
      (fun s t => (corners s t).symm ▸ each s (!t)) (zones.trans ne)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.registered_ten_mod_two
