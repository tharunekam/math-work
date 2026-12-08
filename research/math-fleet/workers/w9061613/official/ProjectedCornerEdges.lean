import ProjectionGeometry
import ClassifiedTriple
import OppositeTriples
import ShallowEdge
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (pattern transposeType)

theorem indexed_triple {n : Nat} (large : 30≤n) {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (s t : Bool)
    (lower : 2≤cornerCount n (BoardHoles n F) s t)
    (three : (zoneHoles n (BoardHoles n F) (cornerZone s t)).card=3) :
    ∃ i<576, ∀ x<15, ∀ y<15, defect (n:=n) F (frame n s t (x,y)) ↔ (x,y)∈triple i := by
  obtain ⟨a,b,k,_,_,_,_,listed,physical⟩ := classified_triple large pack s t lower three
  obtain ⟨i,bound,cells⟩ := listed_coordinates listed
  refine ⟨i,bound,?_⟩
  intro x hx y hy
  simpa [cells] using physical x hx y hy

theorem pair_pattern {q : Nat} (hq : q<4) (x y : Nat) : (x,y)∈pair q ↔ pattern q x y := by
  have finite : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases finite with h|h|h|h <;> subst q <;> simp [pair,ordinaryPoints,pattern] <;> omega

theorem mate_agrees {q : Nat} (hq : q<4) : mateType q=transposeType q := by
  have finite : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases finite with h|h|h|h <;> subst q <;> decide

theorem shallow_side {n i q : Nat} (large : 50≤n) (hi : i<576) (hq : q<4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) (swap : Bool)
    (near : ∀ x<15, ∀ y<15, defect (n:=n) F (x,y) ↔ oriented swap x y ∈ triple i)
    (far : ∀ x<15, ∀ y<15, defect (n:=n) F (n-1-x,y) ↔ pattern q x y)
    (clear : ∀ x, 15≤x → x<n-15 → ∀ y<15, ¬defect (n:=n) F (x,y)) :
    (flag (projection i swap) (n%6)).testBit q=true := by
  apply physical_shallow_edge large (projection_bounds ⟨i,hi⟩ swap) hq pack
  · intro x hx y hy
    by_cases first : x<15
    · exact (near x first y (by omega)).trans (projection_bits ⟨i,hi⟩ swap ⟨x,first⟩ ⟨y,hy⟩).symm
    · simp [bits,first,clear x (by omega) hx y (by omega)]
  · intro x hx y hy
    exact (far x (by omega) y (by omega)).trans ((pair_pattern hq x y).symm.trans
      (double_bits ⟨q,hq⟩ ⟨x,by omega⟩ ⟨y,hy⟩).symm)
  · intro x positions y hy hole
    have localIndex : n-1-x<15 ∧ 4≤n-1-x := by rcases positions with h|h <;> omega
    have refl : n-1-(n-1-x)=x := by rcases positions with h|h <;> omega
    have active := (far (n-1-x) localIndex.1 y (by omega)).mp (by simpa only [refl] using hole)
    exact pattern_outside localIndex.2 active

theorem corner_flags {n i q u : Nat} (large : 50≤n) (hi : i<576) (hq : q<4) (hu : u<4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) (s t : Bool)
    (nearby : ∀ x<15, ∀ y<15, defect (n:=n) F (frame n s t (x,y)) ↔ (x,y)∈triple i)
    (vertical : ∀ x<15, ∀ y<15, defect (n:=n) F (frame n (!s) t (x,y)) ↔ pattern q x y)
    (horizontal : ∀ x<15, ∀ y<15, defect (n:=n) F (frame n s (!t) (x,y)) ↔ pattern u x y)
    (west : (zoneHoles n (BoardHoles n F) (sideStrip t)).card=0)
    (north : (zoneHoles n (BoardHoles n F) (topStrip s)).card=0) :
    (flag (projection i false) (n%6)).testBit q=true ∧
    (flag (projection i true) (n%6)).testBit (mateType u)=true := by
  let G := mapPacking (frame n s t) F
  have real (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) G (x,y) ↔ (x,y)∈triple i :=
    (framed_defect s t F _).trans (nearby x hx y hy)
  have lu := mate_agrees hu
  have bounded : transposeType u<4 := by unfold transposeType; split <;> omega
  constructor
  · apply shallow_side large hi hq (framed_packing s t pack) false
    · exact real
    · intro x hx y hy
      have eq : frame n s t (n-1-x,y)=frame n (!s) t (x,y) := by
        simp [frame,coord_flip (n:=n) s (by omega : x<n)]
      rw [framed_defect,eq]
      exact vertical x hx y hy
    · intro x lo hg y hy hole
      exact zone_zero west (clean_side_location (by omega) s t lo hg hy).1 ((framed_defect s t F _).mp hole)
  · rw [lu]
    apply shallow_side large hi bounded (transpose_packing (framed_packing s t pack)) true
    · intro x hx y hy
      exact (transposed_defect G x y).trans (real y hy x hx)
    · intro x hx y hy
      have eq : frame n s t (y,n-1-x)=frame n s (!t) (y,x) := by
        simp [frame,coord_flip (n:=n) t (by omega : x<n)]
      rw [transposed_defect,framed_defect,eq]
      exact (horizontal y hy x hx).trans (transposed_pattern hu x y)
    · intro x lo hg y hy hole
      exact zone_zero north (clean_side_location (by omega) s t lo hg hy).2
        ((framed_defect s t F _).mp ((transposed_defect G x y).mp hole))

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.indexed_triple
#print axioms PentominoPhysicalZones.corner_flags
