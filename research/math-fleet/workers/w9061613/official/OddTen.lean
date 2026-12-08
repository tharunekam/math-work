import PhysicalDiagonalCharge
import DiagonalReflection
import ExceptionalGeometry
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal

theorem odd_normalized {n : Nat} (large : 30≤n) (odd : n%2=1)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (top : (zoneHoles n (BoardHoles n F) .nw).card=3) : False := by
  have ⟨diagonal,north,east,south,west⟩ := opposite_triples (by omega) pack each total (by omega) (by omega)
  have ⟨nw3,ne2,se3,sw2⟩ := diagonal.resolve_right (by rintro ⟨h,_⟩; omega)
  obtain ⟨a,av,A⟩ := indexed_triple (by omega) pack false false (each false false) nw3
  obtain ⟨t,tv,T⟩ := indexed_triple (by omega) pack true true (each true true) se3
  obtain ⟨b,bv,B⟩ := classified_corner (by omega) pack false true (each false true) ne2
  obtain ⟨c,cv,C⟩ := classified_corner (by omega) pack true false (each true false) sw2
  have first := corner_flags large av cv bv pack false false A C B west north
  have second := corner_flags large tv bv cv pack true true T B C east south
  have nflags : nw (n%6) a b c=true := by simpa only [nw,Bool.and_eq_true_iff] using first
  have sflags : se (n%6) t b c=true := by simpa only [se,Bool.and_eq_true_iff] using second
  have exacts := exact_four (F:=F) (by omega) total av bv cv tv
    (fun p hp => by
      have small := (point_bounds.1 ⟨a,av⟩).2.2 p hp
      exact (A p.1 small.1 p.2 small.2).mpr hp)
    (fun p hp => by
      have small := (point_bounds.2 ⟨b,bv⟩).2.2 p hp
      exact (B p.1 small.1 p.2 small.2).mpr ((pair_pattern bv _ _).mp hp))
    (fun p hp => by
      have small := (point_bounds.2 ⟨c,cv⟩).2.2 p hp
      exact (C p.1 small.1 p.2 small.2).mpr ((pair_pattern cv _ _).mp hp))
    (fun p hp => by
      have small := (point_bounds.1 ⟨t,tv⟩).2.2 p hp
      exact (T p.1 small.1 p.2 small.2).mpr hp)
  have signed := physical_signature (by omega) odd pack av bv cv tv exacts.1 exacts.2
  have exception := final_two (by omega : n%6=1 ∨ n%6=3 ∨ n%6=5)
    av tv bv cv nflags sflags signed
  exact impossible_exceptions large pack (exception.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)) A C B west north

/-- On any odd side of length at least thirty, ten physical holes are
impossible under the four registered 9-square lower bounds. -/
theorem registered_ten_odd : ∀ n≥30, n%2=1 → ConstrainedExcluded n 10 := by
  intro n large odd F pack total each _
  obtain ⟨orientation,_⟩ := opposite_triples (by omega) pack each total (by omega) (by omega)
  rcases orientation with ⟨nw,_,_,_⟩ | ⟨_,ne,_,_⟩
  · exact odd_normalized large odd pack total each nw
  · obtain ⟨size,corners,zones⟩ := mirror_holes (by omega) F
    apply odd_normalized large odd (framed_packing false true pack) (size.trans total)
      (fun s t => (corners s t).symm ▸ each s (!t)) (zones.trans ne)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.odd_normalized
#print axioms PentominoPhysicalZones.registered_ten_odd
