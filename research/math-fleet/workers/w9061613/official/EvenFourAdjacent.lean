import AdjacentValues
import AdjacentEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal

/-- With ten holes, two triple corners on the same edge force four concrete
patterns whose signed differences contradict the transfer on the other three edges. -/
theorem even_four_adjacent {n : Nat} (large : 30≤n) (fourth : n%6=4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (nw3 : (zoneHoles n (BoardHoles n F) .nw).card=3)
    (ne3 : (zoneHoles n (BoardHoles n F) .ne).card=3) : False := by
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have low (s t : Bool) : 2≤c (cornerZone s t) := by
    have sub := Finset.card_le_card (zone_contains_registered large H s t)
    rw [actualCorner_card (by omega)] at sub
    exact Nat.le_trans (each s t) sub
  have swLow : 2≤c .sw := low true false
  have seLow : 2≤c .se := low true true
  have budget : c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤H.card := actual_perimeter n H
  change c .nw=3 at nw3
  change c .ne=3 at ne3
  change H.card=10 at total
  have sw2 : c .sw=2 := by omega
  have se2 : c .se=2 := by omega
  have west : c .west=0 := by omega
  have east : c .east=0 := by omega
  have south : c .south=0 := by omega
  obtain ⟨a,av,A⟩ := indexed_triple large pack false false (each false false) nw3
  obtain ⟨u,uv,U⟩ := indexed_triple large pack false true (each false true) ne3
  obtain ⟨b,bv,B⟩ := classified_corner large pack true false (each true false) sw2
  obtain ⟨d,dv,D⟩ := classified_corner large pack true true (each true true) se2
  have ax := one_mixed_direction large av bv pack false false A B west
  have ux := one_mixed_direction large uv dv pack false true U D east
  have bd := horizontal_doubles large bv dv pack true false B D south
  rw [fourth] at ax ux bd
  let L := adjacentLists a u b d
  obtain ⟨ua,la,ba⟩ := point_bounds.1 ⟨a,av⟩
  obtain ⟨uu,lu,bu⟩ := point_bounds.1 ⟨u,uv⟩
  obtain ⟨ub,lb,bb⟩ := point_bounds.2 ⟨b,bv⟩
  obtain ⟨ud,ld,bd'⟩ := point_bounds.2 ⟨d,dv⟩
  have clean (s t : Bool) : (L s t).Nodup := by
    cases s <;> cases t <;> first | exact ua | exact uu | exact ub | exact ud
  have small (s t : Bool) : ∀ p∈L s t,p.1<15 ∧ p.2<15 := by
    cases s <;> cases t <;> first | exact ba | exact bu | exact bb | exact bd'
  have holes (s t : Bool) (p : Cell) (hp : p∈L s t) : defect (n:=n) F (frame n s t p) := by
    obtain ⟨x,y⟩ := p
    have bounds := small s t (x,y) hp
    cases s <;> cases t
    · exact (A x bounds.1 y bounds.2).mpr hp
    · exact (U x bounds.1 y bounds.2).mpr hp
    · exact (B x bounds.1 y bounds.2).mpr ((pair_pattern bv x y).mp hp)
    · exact (D x bounds.1 y bounds.2).mpr ((pair_pattern dv x y).mp hp)
  obtain ⟨unique,sub⟩ := corner_subset large L clean small holes
  have entire : (cornerList n L).toFinset=BoardHoles n F := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [total,List.card_toFinset,unique.dedup]
    simp [cornerList,L,adjacentLists,la,lu,lb,ld]
  have signed := signature_of_holes pack (cornerList n L) unique entire
  rw [residue_list large L small,fourth] at signed
  exact no_adjacent_values av uv bv dv ax ux bd (by simpa [physicalBoard,L] using signed)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.even_four_adjacent
