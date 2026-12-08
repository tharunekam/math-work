import OnlyDoublesZero
import ZeroDoubleSigned
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (all_certificates)
theorem no_clear_vertical_zero {n : Nat} (sides : n=60 ∨ (90≤n ∧ n%6=0))
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (west : (zoneHoles n (BoardHoles n F) .west).card=0)
    (east : (zoneHoles n (BoardHoles n F) .east).card=0) : False := by
  have big : 60≤n := by rcases sides with rfl|⟨h,_⟩ <;> omega
  have large : 30≤n := by omega
  have phase : n%6=0 := by rcases sides with rfl|⟨_,h⟩ <;> omega
  let H := BoardHoles n F
  let count := fun z => (zoneHoles n H z).card
  have nw : count .nw=2 := all_double_zero sides pack total each false false
  have ne : count .ne=2 := all_double_zero sides pack total each false true
  have sw : count .sw=2 := all_double_zero sides pack total each true false
  have se : count .se=2 := all_double_zero sides pack total each true true
  have budget : count .nw+count .ne+count .se+count .sw+count .north+count .east+count .south+count .west≤H.card :=
    actual_perimeter n H
  have nn : count .north≠0 :=
    fun h=>contradictory_corner large pack each all_certificates false false nw sw ne west h
  have sn : count .south≠0 :=
    fun h=>contradictory_corner large pack each all_certificates true false sw nw se west h
  change H.card=10 at total
  change count .west=0 at west
  change count .east=0 at east
  have north : count .north=1 := by omega
  have south : count .south=1 := by omega
  obtain ⟨a,av,A⟩ := classified_corner large pack false false (each false false) nw
  obtain ⟨b,bv,B⟩ := classified_corner large pack false true (each false true) ne
  obtain ⟨c,cv,C⟩ := classified_corner large pack true false (each true false) sw
  obtain ⟨d,dv,D⟩ := classified_corner large pack true true (each true true) se
  have va := vertical_doubles large av cv pack false false A C west
  have vb := vertical_doubles large bv dv pack false true B D east
  rw [phase] at va vb
  let L := doubleLists a b c d
  obtain ⟨ua,la,ba⟩ := point_bounds.2 ⟨a,av⟩
  obtain ⟨ub,lb,bb⟩ := point_bounds.2 ⟨b,bv⟩
  obtain ⟨uc,lc,bc⟩ := point_bounds.2 ⟨c,cv⟩
  obtain ⟨ud,ld,bd⟩ := point_bounds.2 ⟨d,dv⟩
  have distinct (s t : Bool) : (L s t).Nodup := by
    cases s <;> cases t <;> first | exact ua | exact ub | exact uc | exact ud
  have small (s t : Bool) : ∀ p∈L s t,p.1<15 ∧ p.2<15 := by
    cases s <;> cases t <;> first | exact ba | exact bb | exact bc | exact bd
  have real (s t : Bool) (p : Cell) (hp : p∈L s t) : defect (n:=n) F (frame n s t p) := by
    obtain ⟨x,y⟩ := p
    have bounds := small s t (x,y) hp
    cases s <;> cases t
    · exact (A x bounds.1 y bounds.2).mpr ((pair_pattern av x y).mp hp)
    · exact (B x bounds.1 y bounds.2).mpr ((pair_pattern bv x y).mp hp)
    · exact (C x bounds.1 y bounds.2).mpr ((pair_pattern cv x y).mp hp)
    · exact (D x bounds.1 y bounds.2).mpr ((pair_pattern dv x y).mp hp)
  obtain ⟨unique,sub⟩ := corner_subset large L distinct small real
  obtain ⟨r,y,lr,hr,by',holeP,tagP⟩ := tagged_horizontal large phase av bv pack false A B north
  obtain ⟨s,z,ls,hs,bz,holeQ,tagQ⟩ := tagged_horizontal large phase cv dv pack true C D south
  let P := frame n false false (y,r)
  let Q := frame n true false (z,s)
  have np : PentominoNineHoles.locate n P=.north := (clean_side_location large false false lr hr by').2
  have sq : PentominoNineHoles.locate n Q=.south := (clean_side_location large true false ls hs bz).2
  have outsideP : P∉cornerList n L := outside_list large small false (Or.inr np)
  have outsideQ : Q∉cornerList n L := outside_list large small true (Or.inr sq)
  have ne : P≠Q := by intro eq; rw [eq,sq] at np; contradiction
  obtain ⟨cleanQ,subQ⟩ := extend_marked unique sub holeQ outsideQ
  obtain ⟨cleanPQ,subPQ⟩ := extend_marked cleanQ subQ holeP (show P∉Q::cornerList n L by simp [ne,outsideP])
  have len : H.card=(P::Q::cornerList n L).length := by simp [cornerList,L,doubleLists,la,lb,lc,ld,total]
  have entire := full_if_counted cleanPQ subPQ len
  have sign := signature_of_holes pack _ cleanPQ entire
  have redP : pointResidues P=(y%6,r%6) := rfl
  have redQ : pointResidues Q=PentominoZeroEdge.loosePoint false (s%6) z :=
    (far_place_details big phase false ls hs bz).2.2
  simp only [List.map_cons,residue_list large L small,phase,redP,redQ] at sign
  exact PentominoZeroEdge.double_no_tags av bv cv dv (Nat.mod_lt _ (by decide)) by'
    (Nat.mod_lt _ (by decide)) bz va vb tagP tagQ (by simpa [L,physicalBoard] using sign)

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.no_clear_vertical_zero
