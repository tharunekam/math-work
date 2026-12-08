import ClassifiedCorner
import Perpendicular
import FrontierChecks
namespace PentominoPhysicalZones

open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoOrdinaryFrontier
open PentominoNineHoles (Zone locate)

def sideStrip (t : Bool) : Zone := if t then .east else .west
def topStrip (s : Bool) : Zone := if s then .south else .north

theorem center_coord {n x : Nat} (s : Bool) (lo : 15≤x) (hi : x<n-15) :
    15≤coordinate n s x ∧ coordinate n s x+15<n := by
  have xb : x<n := by omega
  cases s <;> simp [coordinate,xb] <;> omega

theorem clean_side_location {n x y : Nat} (large : 30≤n) (s t : Bool)
    (lo : 15≤x) (hi : x<n-15) (hy : y<15) :
    locate n (frame n s t (x,y))=sideStrip t ∧ locate n (frame n s t (y,x))=topStrip s := by
  have a := center_coord s lo hi
  have b := center_coord t lo hi
  have yb : y<n := by omega
  have xb : x<n := by omega
  have yr : ¬n-1-y<15 := by omega
  have ye : n≤n-1-y+15 := by omega
  have xlo : ¬x<15 := by omega
  have xhi : ¬n≤x+15 := by omega
  have rlo : ¬n-1-x<15 := by omega
  have rhi : ¬n≤n-1-x+15 := by omega
  cases s <;> cases t <;>
    simp [frame,coordinate,locate,sideStrip,topStrip,hy,xb,yb,yr,ye,xlo,xhi,rlo,rhi]

theorem contradictory_corner {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (each : ∀ s t,2≤cornerCount n (BoardHoles n F) s t)
    (record : ∀ b<514, block b=true) (s t : Bool)
    (near : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=2)
    (opposite : (zoneHoles n (BoardHoles n F) (cornerZone (!s) t)).card=2)
    (beside : (zoneHoles n (BoardHoles n F) (cornerZone s (!t))).card=2)
    (west : (zoneHoles n (BoardHoles n F) (sideStrip t)).card=0)
    (north : (zoneHoles n (BoardHoles n F) (topStrip s)).card=0) : False := by
  obtain ⟨p,hp,NW⟩ := classified_corner large pack s t (each s t) near
  obtain ⟨q,hq,SW⟩ := classified_corner large pack (!s) t (each (!s) t) opposite
  obtain ⟨u,hu,NE⟩ := classified_corner large pack s (!t) (each s (!t)) beside
  have ut : transposeType u<4 := by unfold transposeType; split <;> omega
  obtain ⟨cert,seams⟩ := dictionary_certificates record
  apply impossible_NW large hp hq ut (framed_packing s t pack) bucket (by decide) cert seams
    (fun _ ht => origin ht)
  · intro x hx y hy
    exact (framed_defect s t F (x,y)).trans (NW x hx y hy)
  · intro x hx y hy
    have eq : frame n s t (n-1-x,y)=frame n (!s) t (x,y) := by
      simp [frame,coord_flip (n:=n) s (by omega : x<n)]
    rw [framed_defect,eq]
    exact SW x hx y hy
  · intro x hx y hy
    have eq : frame n s t (y,n-1-x)=frame n s (!t) (y,x) := by
      simp [frame,coord_flip (n:=n) t (by omega : x<n)]
    rw [framed_defect,eq]
    exact (NE y hy x hx).trans (transposed_pattern hu x y)
  · intro x lo hi y hy hole
    exact zone_zero west (clean_side_location large s t lo hi hy).1 ((framed_defect s t F (x,y)).mp hole)
  · intro x lo hi y hy hole
    exact zone_zero north (clean_side_location large s t lo hi hy).2 ((framed_defect s t F (y,x)).mp hole)

/-- The only additional premise is the 514 bounded, executable blocks of the
explicit depth-fifteen strip dictionary. All geometric and packing semantics
use the actual registered theorem statement. -/
theorem nine_large_of_dictionary (record : ∀ b<514, block b=true) :
    ∀ n≥30, ConstrainedExcluded n 9 := by
  intro n large F pack total each _
  have forced := physical_double_corner large (BoardHoles n F) total each
  rcases forced with ⟨nw,ne,sw,west,north⟩|⟨ne,se,nw,north,east⟩|
    ⟨se,sw,ne,east,south⟩|⟨sw,nw,se,south,west⟩
  · exact contradictory_corner large pack each record false false nw sw ne west north
  · exact contradictory_corner large pack each record false true ne se nw east north
  · exact contradictory_corner large pack each record true true se ne sw east south
  · exact contradictory_corner large pack each record true false sw nw se west south

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.nine_large_of_dictionary
