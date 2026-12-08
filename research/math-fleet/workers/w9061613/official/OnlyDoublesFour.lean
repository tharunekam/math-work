import UniqueTripleFour
import SingleTripleEdges
import SingleTripleValues
import LooseHoleLists
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal

theorem no_nw_triple_four {n : Nat} (large : 30≤n) (fourth : n%6=4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (nw3 : (zoneHoles n (BoardHoles n F) .nw).card=3) : False := by
  let H := BoardHoles n F
  let c := fun z => (zoneHoles n H z).card
  have bounds (s t : Bool) : 2≤c (cornerZone s t) ∧ c (cornerZone s t)≤3 := by
    have sub := Finset.card_le_card (zone_contains_registered large H s t)
    rw [actualCorner_card (by omega)] at sub
    exact ⟨Nat.le_trans (each s t) sub,ten_corner_bound large pack each total s t⟩
  have neBound : 2≤c .ne ∧ c .ne≤3 := bounds false true
  have swBound : 2≤c .sw ∧ c .sw≤3 := bounds true false
  have seBound : 2≤c .se ∧ c .se≤3 := bounds true true
  have ⟨ne',sw',se'⟩ := unique_triple_four large fourth pack total each false false nw3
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
  have dry : c .east=0 ∨ c .south=0 := by omega
  obtain ⟨a,av,A⟩ := indexed_triple large pack false false (each false false) nw3
  obtain ⟨b,bv,B⟩ := classified_corner large pack false true (each false true) ne2
  obtain ⟨u,uv,U⟩ := classified_corner large pack true false (each true false) sw2
  obtain ⟨d,dv,D⟩ := classified_corner large pack true true (each true true) se2
  have ac := corner_flags large av uv bv pack false false A U B west north
  have pass : nw 4 a b u=true := by simpa only [fourth,nw,Bool.and_eq_true_iff] using ac
  have ord : PentominoOrdinaryFrontier.allowed 4 b d=true ∨ PentominoOrdinaryFrontier.allowed 4
      (PentominoOrdinaryFrontier.transposeType u) (PentominoOrdinaryFrontier.transposeType d)=true := by
    rcases dry with e|s
    · exact Or.inl (by simpa only [fourth] using vertical_doubles large bv dv pack false true B D e)
    · exact Or.inr (by simpa only [fourth] using horizontal_doubles large uv dv pack true false U D s)
  have bans := one_triple_exceptions large av bv uv pack A B U west north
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
  have len : H.card=(cornerList n L).length+1 := by simp [cornerList,L,oneLists,la,lb,lu,ld,total]
  obtain ⟨p,distinct,entire⟩ := complete_one unique sub len
  have sign := signature_of_holes pack (p::cornerList n L) distinct entire
  simp only [List.map_cons,residue_list large L small,fourth] at sign
  exact no_single_values av bv uv dv (Nat.mod_lt p.1 (by decide)) (Nat.mod_lt p.2 (by decide)) pass ord bans
    (by simpa [pointResidues,physicalBoard,L] using sign)

theorem all_double_four {n : Nat} (large : 30≤n) (fourth : n%6=4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t) (s t : Bool) :
    (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=2 := by
  have low := Finset.card_le_card (zone_contains_registered large (BoardHoles n F) s t)
  rw [actualCorner_card (by omega)] at low
  have lower := Nat.le_trans (each s t) low
  have upper := ten_corner_bound large pack each total s t
  by_contra bad
  have triple : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=3 := by omega
  obtain ⟨size,smaller,zones⟩ := reflected_counts large s t F
  apply no_nw_triple_four large fourth (framed_packing s t pack) (size.trans total)
    (fun a b=>(smaller a b).symm ▸ each (turn s a) (turn t b))
  apply (zones false false).trans
  cases s <;> cases t <;> exact triple

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.no_nw_triple_four
#print axioms PentominoPhysicalZones.all_double_four
