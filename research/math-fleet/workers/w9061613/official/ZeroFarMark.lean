import MarkedHoleLists
import ZeroSingleSigned
import SingleTripleEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoPhysical PentominoHoleExclusions PentominoShallowDiagonal
open PentominoOrdinaryFrontier (transposeType allowed)
open PentominoNineHoles (locate)

def farPlace (n : Nat) (east : Bool) (u v : Nat) : Cell :=
  if east then frame n false true (u,v) else frame n true false (v,u)

theorem far_place_details {n u v : Nat} (large : 60≤n) (phase : n%6=0) (east : Bool)
    (lo : 15≤u) (hi : u<n-15) (vb : v<15) :
    locate n (farPlace n east u v)=(if east then .east else .south) ∧
    (22≤(farPlace n east u v).1 ∨ 22≤(farPlace n east u v).2) ∧
    pointResidues (farPlace n east u v)=PentominoZeroEdge.loosePoint east (u%6) v := by
  cases east
  · refine ⟨(clean_side_location (by omega) true false lo hi vb).2,Or.inl ?_,?_⟩
    · change 22≤coordinate n true v
      simp [coordinate,show v<n by omega]; omega
    · have h := reduced_frame (n:=n) true false (v,u) (by dsimp; omega) (by dsimp; omega)
      simpa [farPlace,phase,PentominoZeroEdge.loosePoint,actual,residue] using h
  · refine ⟨(clean_side_location (by omega) false true lo hi vb).1,Or.inr ?_,?_⟩
    · change 22≤coordinate n true v
      simp [coordinate,show v<n by omega]; omega
    · have h := reduced_frame (n:=n) false true (u,v) (by dsimp; omega) (by dsimp; omega)
      simpa [farPlace,phase,PentominoZeroEdge.loosePoint,actual,residue] using h

theorem far_mark {n b c d : Nat} (large : 60≤n) (phase : n%6=0) (bv : b<4) (cv : c<4) (dv : d<4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (B : matches (n:=n) F false true b)
    (C : matches (n:=n) F true false c) (D : matches (n:=n) F true true d)
    (either :
      ((zoneHoles n (BoardHoles n F) .east).card=1 ∧ (zoneHoles n (BoardHoles n F) .south).card=0) ∨
      ((zoneHoles n (BoardHoles n F) .east).card=0 ∧ (zoneHoles n (BoardHoles n F) .south).card=1)) :
    ∃ (east : Bool) (u v : Nat),15≤u ∧ u<n-15 ∧ v<15 ∧ farPlace n east u v∈BoardHoles n F ∧
      PentominoZeroEdge.marker east b c d (u%6) v=true ∧ PentominoZeroEdge.otherEdge east b c d=true := by
  rcases either with ⟨dirty,dry⟩|⟨dry,dirty⟩
  · obtain ⟨u,v,lo,hi,vb,hole,tag⟩ := tagged_vertical (by omega) phase bv dv pack true B D dirty
    exact ⟨true,u,v,lo,hi,vb,hole,tag,by
      simpa only [phase] using horizontal_doubles (by omega) cv dv pack true false C D dry⟩
  · obtain ⟨u,v,lo,hi,vb,hole,tag⟩ := tagged_horizontal (by omega) phase cv dv pack true C D dirty
    exact ⟨false,u,v,lo,hi,vb,hole,tag,by
      simpa only [phase] using vertical_doubles (by omega) bv dv pack false true B D dry⟩

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.far_place_details
#print axioms PentominoPhysicalZones.far_mark
