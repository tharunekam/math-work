import OnlyDoublesFour
import FourDoubleValues
import EqualHorizontal
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (all_certificates)

theorem no_clear_vertical_four {n : Nat} (large : 30≤n) (fourth : n%6=4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (total : (BoardHoles n F).card=10)
    (each : ∀ s t, 2≤cornerCount n (BoardHoles n F) s t)
    (west : (zoneHoles n (BoardHoles n F) .west).card=0)
    (east : (zoneHoles n (BoardHoles n F) .east).card=0) : False := by
  let H := BoardHoles n F
  let count := fun z => (zoneHoles n H z).card
  have nw : count .nw=2 := all_double_four large fourth pack total each false false
  have ne : count .ne=2 := all_double_four large fourth pack total each false true
  have sw : count .sw=2 := all_double_four large fourth pack total each true false
  have se : count .se=2 := all_double_four large fourth pack total each true true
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
  rw [fourth] at va vb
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
  have len : H.card=(cornerList n L).length+2 := by simp [cornerList,L,doubleLists,la,lb,lc,ld,total]
  obtain ⟨p,q,clean,entire⟩ := complete_two unique sub len
  have sign := signature_of_holes pack (p::q::cornerList n L) clean entire
  simp only [List.map_cons,residue_list large L small,fourth] at sign
  have smallP (v : Cell) : (pointResidues v).1<6 ∧ (pointResidues v).2<6 :=
    ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  rcases equal_from_signed av bv cv dv _ _ (smallP p) (smallP q) va vb
    (by simpa [L,physicalBoard] using sign) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact equal_horizontal_not_single large fourth pack false A B north
  · exact equal_horizontal_not_single large fourth pack true C D south

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.no_clear_vertical_four
