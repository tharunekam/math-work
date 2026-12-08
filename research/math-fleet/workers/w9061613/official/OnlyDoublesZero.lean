import UniqueTripleZero
import ZeroFarMark
import ZeroLastWindow
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
theorem no_nw_triple_zero {n : Nat} (sides : n=60 ∨ (90≤n ∧ n%6=0))
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (nw3 : (zoneHoles n (BoardHoles n F) .nw).card=3) : False := by
  have big : 60≤n := by rcases sides with rfl|⟨h,_⟩ <;> omega
  have large : 30≤n := by omega
  have phase : n%6=0 := by rcases sides with rfl|⟨_,h⟩ <;> omega
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have bounds (s t : Bool) : 2≤c (cornerZone s t) ∧ c (cornerZone s t)≤3 := by
    have sub := Finset.card_le_card (zone_contains_registered large H s t)
    rw [actualCorner_card (by omega)] at sub
    exact ⟨Nat.le_trans (each s t) sub,ten_corner_bound large pack each total s t⟩
  have neBound : 2≤c .ne ∧ c .ne≤3 := bounds false true
  have swBound : 2≤c .sw ∧ c .sw≤3 := bounds true false
  have seBound : 2≤c .se ∧ c .se≤3 := bounds true true
  have ⟨ne',sw',se'⟩ := unique_triple_zero sides pack total each false false nw3
  change c .ne≠3 at ne'
  change c .sw≠3 at sw'
  change c .se≠3 at se'
  have ne2 : c .ne=2 := by omega
  have sw2 : c .sw=2 := by omega
  have se2 : c .se=2 := by omega
  have budget : c .nw+c .ne+c .se+c .sw+c .north+c .east+c .south+c .west≤H.card := actual_perimeter n H
  change c .nw=3 at nw3
  change H.card=10 at total
  have forced : ¬(c .east=0 ∧ c .south=0) :=
    fun h=>contradictory_corner large pack each PentominoOrdinaryFrontier.all_certificates true true
      se2 ne2 sw2 h.1 h.2
  have west : c .west=0 := by omega
  have north : c .north=0 := by omega
  have dry : (c .east=1 ∧ c .south=0) ∨ (c .east=0 ∧ c .south=1) := by omega
  obtain ⟨a,av,A⟩ := indexed_triple large pack false false (each false false) nw3
  obtain ⟨b,bv,B⟩ := classified_corner large pack false true (each false true) ne2
  obtain ⟨u,uv,U⟩ := classified_corner large pack true false (each true false) sw2
  obtain ⟨d,dv,D⟩ := classified_corner large pack true true (each true true) se2
  have ac := corner_flags large av uv bv pack false false A U B west north
  have pass : nw 0 a b u=true := by simpa only [phase,nw,Bool.and_eq_true_iff] using ac
  let L := oneLists a b u d
  obtain ⟨ua,la,ba⟩ := point_bounds.1 ⟨a,av⟩
  obtain ⟨uu,lu,bu⟩ := point_bounds.2 ⟨u,uv⟩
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
    · exact (B x bounds.1 y bounds.2).mpr ((pair_pattern bv x y).mp hp)
    · exact (U x bounds.1 y bounds.2).mpr ((pair_pattern uv x y).mp hp)
    · exact (D x bounds.1 y bounds.2).mpr ((pair_pattern dv x y).mp hp)
  obtain ⟨unique,sub⟩ := corner_subset large L clean small holes
  obtain ⟨dir,k,v,lok,hik,smallV,marked,tag,ord⟩ := far_mark big phase bv uv dv pack B U D dry
  obtain ⟨placed,distant,residues⟩ := far_place_details big phase dir lok hik smallV
  have outside : farPlace n dir k v∉cornerList n L := by
    cases dir
    · exact outside_list large small true (Or.inr placed)
    · exact outside_list large small true (Or.inl placed)
  obtain ⟨distinct,extended⟩ := extend_marked unique sub marked outside
  have len : H.card=(farPlace n dir k v::cornerList n L).length := by
    simp [cornerList,L,oneLists,la,lb,lu,ld,total]
  have entire := full_if_counted distinct extended len
  have sign := signature_of_holes pack _ distinct entire
  simp only [List.map_cons,residue_list large L small,phase,residues] at sign
  have result := PentominoZeroEdge.located_rejection dir av bv uv dv (Nat.mod_lt _ (by decide))
    smallV pass ord tag (by simpa [L,physicalBoard] using sign)
  rcases result with final|westTest|northTest
  · apply PentominoZeroEdge.final_window (by omega) pack final
    exact near_square big distant small entire
  · obtain ⟨depth,db,h|h⟩ := PentominoZeroEdge.extract_secondary westTest
    · exact PentominoZeroEdge.vertical_direct sides db pack false false (zero_triple_match av A)
        (zero_pair_match uv U) west h
    · exact PentominoZeroEdge.vertical_direct sides db pack true false (zero_pair_match uv U)
        (zero_triple_match av A) west h
  · obtain ⟨depth,db,h|h⟩ := PentominoZeroEdge.extract_secondary northTest
    · exact PentominoZeroEdge.horizontal_direct sides db (by omega) (by omega) pack false false
        (zero_triple_match av A) (zero_pair_match bv B) north h
    · exact PentominoZeroEdge.horizontal_direct sides db (by omega) (by omega) pack false true
        (zero_pair_match bv B) (zero_triple_match av A) north h

theorem all_double_zero {n : Nat} (sides : n=60 ∨ (90≤n ∧ n%6=0))
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t) (s t : Bool) :
    (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=2 := by
  have large : 30≤n := by rcases sides with rfl|⟨h,_⟩ <;> omega
  have low := Finset.card_le_card (zone_contains_registered large (BoardHoles n F) s t)
  rw [actualCorner_card (by omega)] at low
  have lower := Nat.le_trans (each s t) low
  have upper := ten_corner_bound large pack each total s t
  by_contra bad
  have triple : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=3 := by omega
  obtain ⟨size,smaller,zones⟩ := reflected_counts large s t F
  apply no_nw_triple_zero sides (framed_packing s t pack) (size.trans total)
    (fun a b=>(smaller a b).symm ▸ each (turn s a) (turn t b))
  apply (zones false false).trans
  cases s <;> cases t <;> exact triple

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.no_nw_triple_zero
#print axioms PentominoPhysicalZones.all_double_zero
