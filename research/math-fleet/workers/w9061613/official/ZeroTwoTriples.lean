import ZeroSignedSquares
import ZeroAllGroups
import AdjacentEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal

theorem zero_triple_match {n i : Nat} (iv : i<576) {F : Finset (Finset Cell)} {s t : Bool}
    (nearby : ∀ x<15,∀ y<15,defect (n:=n) F (frame n s t (x,y)) ↔ (x,y)∈triple i) :
    PentominoZeroEdge.matches (n:=n) F s t i := by
  simpa only [PentominoZeroEdge.matches,PentominoZeroEdge.catalogue,iv,if_true] using nearby

theorem zero_pair_match {n i : Nat} (iv : i<4) {F : Finset (Finset Cell)} {s t : Bool} (nearby : matches (n:=n) F s t i) :
    PentominoZeroEdge.matches (n:=n) F s t (576+i) := by
  intro x hx y hy
  have no : ¬576+i<576 := by omega
  have sub : 576+i-576=i := by omega
  simpa only [PentominoZeroEdge.catalogue,no,if_false,sub] using (nearby x hx y hy).trans (pair_pattern iv x y).symm

theorem zero_opposite {n : Nat} (sides : n=60 ∨ (90≤n ∧ n%6=0))
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (nw3 : (zoneHoles n (BoardHoles n F) .nw).card=3)
    (se3 : (zoneHoles n (BoardHoles n F) .se).card=3) : False := by
  have large : 30≤n := by rcases sides with rfl|⟨h,_⟩ <;> omega
  have phase : n%6=0 := by rcases sides with rfl|⟨_,h⟩ <;> omega
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have low (u v : Bool) : 2≤c (cornerZone u v) := by
    have sub := Finset.card_le_card (zone_contains_registered large H u v)
    rw [actualCorner_card (by omega)] at sub
    exact Nat.le_trans (each u v) sub
  have b : 2≤c .ne := low false true
  have cc : 2≤c .sw := low true false
  have budget : c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤H.card :=
    actual_perimeter n H
  change c .nw=3 at nw3
  change c .se=3 at se3
  change H.card=10 at total
  have ne2 : c .ne=2 := by omega
  have sw2 : c .sw=2 := by omega
  have west : c .west=0 := by omega
  have east : c .east=0 := by omega
  have north : c .north=0 := by omega
  have south : c .south=0 := by omega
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
  have signed := signature_of_holes pack (physicalFour n a b c t) exacts.1 exacts.2
  rw [reduce_four large av bv cv tv,phase] at signed
  rw [phase] at nflags sflags
  have hit := PentominoZeroEdge.diagonal_blocked av tv bv cv nflags sflags (by simpa [physicalBoard] using signed)
  exact PentominoZeroEdge.square_clear sides (by omega) (by omega) (by omega) (by omega)
    PentominoZeroEdge.all_groups pack (zero_triple_match av A) (zero_pair_match bv B) (zero_pair_match cv C) (zero_triple_match tv T)
    west east north south hit

theorem zero_adjacent {n : Nat} (sides : n=60 ∨ (90≤n ∧ n%6=0))
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (nw3 : (zoneHoles n (BoardHoles n F) .nw).card=3)
    (ne3 : (zoneHoles n (BoardHoles n F) .ne).card=3) : False := by
  have large : 30≤n := by rcases sides with rfl|⟨h,_⟩ <;> omega
  have phase : n%6=0 := by rcases sides with rfl|⟨_,h⟩ <;> omega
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
  have north : c .north=0 := by omega
  obtain ⟨a,av,A⟩ := indexed_triple large pack false false (each false false) nw3
  obtain ⟨u,uv,U⟩ := indexed_triple large pack false true (each false true) ne3
  obtain ⟨b,bv,B⟩ := classified_corner large pack true false (each true false) sw2
  obtain ⟨d,dv,D⟩ := classified_corner large pack true true (each true true) se2
  have ax := one_mixed_direction large av bv pack false false A B west
  have ux := one_mixed_direction large uv dv pack false true U D east
  have bd := horizontal_doubles large bv dv pack true false B D south
  rw [phase] at ax ux bd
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
  rw [residue_list large L small,phase] at signed
  have hit := PentominoZeroEdge.adjacent_blocked av uv bv dv ax.1 ux.1 bd (by simpa [physicalBoard,L] using signed)
  exact PentominoZeroEdge.square_clear sides (by omega) (by omega) (by omega) (by omega)
    PentominoZeroEdge.all_groups pack (zero_triple_match av A) (zero_triple_match uv U) (zero_pair_match bv B) (zero_pair_match dv D)
    west east north south hit

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.zero_opposite
#print axioms PentominoPhysicalZones.zero_adjacent
