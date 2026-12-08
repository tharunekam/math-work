import PhysicalSingleOrdinary
import SingleTripleEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (pattern)
open PentominoNineHoles (locate)

/-- A physical horizontal strip with two type-zero endpoints, after a quarter
turn, is the obstructed pair of type-one endpoints. -/
theorem equal_horizontal_not_single {n : Nat} (large : 30≤n) (fourth : n%6=4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (s : Bool)
    (A : matches (n:=n) F s false 0) (B : matches (n:=n) F s true 0)
    (size : (zoneHoles n (BoardHoles n F) (topStrip s)).card=1) : False := by
  classical
  obtain ⟨p,unique⟩ := Finset.card_eq_one.mp size
  have member : p∈zoneHoles n (BoardHoles n F) (topStrip s) := by rw [unique]; simp
  obtain ⟨hole,zone⟩ := Finset.mem_filter.mp member
  obtain ⟨x₀,y₀⟩ := p
  have column : 15≤y₀ ∧ y₀<n-15 := by
    cases s <;> simp [locate,topStrip] at zone <;> split_ifs at zone <;> simp_all <;> omega
  let G := mapPacking (frame n s false) F
  let G' := mapPacking swapPoint G
  have near (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) G' (x,y) ↔ pattern 1 x y := by
    exact (transposed_defect G x y).trans ((framed_defect s false F (y,x)).trans
      ((A y hy x hx).trans (transposed_pattern (by decide : 0<4) x y)))
  have far (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) G' (n-1-x,y) ↔ pattern 1 x y := by
    have eq : frame n s false (y,n-1-x)=frame n s true (y,x) := by
      simp [frame,coordinate,show x<n by omega]
    rw [transposed_defect,framed_defect,eq]
    exact (B y hy x hx).trans (transposed_pattern (by decide : 0<4) x y)
  apply physical_single_one (i:=y₀) (j:=coordinate n s x₀) large fourth
    (transpose_packing (framed_packing s false pack)) near far column.1 column.2
  intro x lo hi y hy
  have wh := (clean_side_location large s false lo hi (by omega : y<15)).2
  rw [transposed_defect,framed_defect]
  have iffPoint : defect (n:=n) F (frame n s false (y,x)) ↔ frame n s false (y,x)=(x₀,y₀) := by
    constructor
    · intro h
      have inSet := Finset.mem_filter.mpr ⟨h,wh⟩
      change frame n s false (y,x)∈zoneHoles n (BoardHoles n F) (topStrip s) at inSet
      rw [unique,Finset.mem_singleton] at inSet
      exact inSet
    · intro eq
      rw [eq]
      exact hole
  rw [iffPoint]
  change (coordinate n s y,coordinate n false x)=(x₀,y₀) ↔ x=y₀ ∧ y=coordinate n s x₀
  change (coordinate n s y,x)=(x₀,y₀) ↔ x=y₀ ∧ y=coordinate n s x₀
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨hb,by rw [←ha,coord_inv]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨coord_inv n s x₀,rfl⟩

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.equal_horizontal_not_single
