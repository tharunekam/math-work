import SingleMarkedOrdinary
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (pattern)
open PentominoNineHoles (locate)

theorem tagged_vertical {n a b : Nat} (large : 30≤n) (zero : n%6=0) (av : a<4) (bv : b<4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (t : Bool)
    (A : matches (n:=n) F false t a) (B : matches (n:=n) F true t b)
    (size : (zoneHoles n (BoardHoles n F) (sideStrip t)).card=1) :
    ∃ u v,15≤u ∧ u<n-15 ∧ v<15 ∧ frame n false t (u,v)∈BoardHoles n F ∧
      PentominoSpent.accepts (a) (b) (u%6) v=true := by
  classical
  obtain ⟨p,unique⟩ := Finset.card_eq_one.mp size
  have mem : p∈zoneHoles n (BoardHoles n F) (sideStrip t) := by rw [unique]; simp
  obtain ⟨hole,zone⟩ := Finset.mem_filter.mp mem
  obtain ⟨x₀,y₀⟩ := p
  have onBoard := Finset.mem_product.mp (Finset.mem_sdiff.mp hole).1
  have xb := Finset.mem_range.mp onBoard.1
  have yb := Finset.mem_range.mp onBoard.2
  have bounds : 15≤x₀ ∧ x₀<n-15 ∧ coordinate n t y₀<15 := by
    cases t <;> simp [locate,sideStrip] at zone <;> simp [coordinate,xb,yb] <;>
      split_ifs at zone <;> simp_all <;> omega
  have samePoint : frame n false t (x₀,coordinate n t y₀)=(x₀,y₀) := by
    change (x₀,coordinate n t (coordinate n t y₀))=(x₀,y₀)
    rw [coord_inv]
  refine ⟨x₀,coordinate n t y₀,bounds.1,bounds.2.1,bounds.2.2,samePoint.symm ▸ hole,?_⟩
  let G := mapPacking (frame n false t) F
  have left (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) : defect (n:=n) G (x,y) ↔ pattern a x y :=
    (framed_defect false t F _).trans (A x hx y hy)
  have right (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) : defect (n:=n) G (n-1-x,y) ↔ pattern b x y := by
    have e : frame n false t (n-1-x,y)=frame n true t (x,y) := by simp [frame,coordinate,show x<n by omega]
    rw [framed_defect,e]
    exact B x hx y hy
  apply ordinary_mark large zero av bv bounds.1 bounds.2.1 bounds.2.2 (framed_packing false t pack) left right
  intro x lo hi y hy
  have whereAt := (clean_side_location large false t lo hi hy).1
  rw [framed_defect]
  have single : defect (n:=n) F (frame n false t (x,y)) ↔ frame n false t (x,y)=(x₀,y₀) := by
    constructor
    · intro h
      have hs : frame n false t (x,y)∈zoneHoles n (BoardHoles n F) (sideStrip t) := Finset.mem_filter.mpr ⟨h,whereAt⟩
      simpa only [unique,Finset.mem_singleton] using hs
    · intro eq
      rw [eq]
      exact hole
  rw [single]
  change (x,coordinate n t y)=(x₀,y₀) ↔ x=x₀ ∧ y=coordinate n t y₀
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha,by rw [←hb,coord_inv]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,coord_inv n t y₀⟩

theorem tagged_horizontal {n a b : Nat} (large : 30≤n) (zero : n%6=0) (av : a<4) (bv : b<4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (s : Bool)
    (A : matches (n:=n) F s false a) (B : matches (n:=n) F s true b)
    (size : (zoneHoles n (BoardHoles n F) (topStrip s)).card=1) :
    ∃ u v,15≤u ∧ u<n-15 ∧ v<15 ∧ frame n s false (v,u)∈BoardHoles n F ∧
      PentominoSpent.accepts (PentominoOrdinaryFrontier.transposeType a) (PentominoOrdinaryFrontier.transposeType b) (u%6) v=true := by
  classical
  obtain ⟨p,unique⟩ := Finset.card_eq_one.mp size
  have mem : p∈zoneHoles n (BoardHoles n F) (topStrip s) := by rw [unique]; simp
  obtain ⟨hole,zone⟩ := Finset.mem_filter.mp mem
  obtain ⟨x₀,y₀⟩ := p
  have onBoard := Finset.mem_product.mp (Finset.mem_sdiff.mp hole).1
  have xb := Finset.mem_range.mp onBoard.1
  have yb := Finset.mem_range.mp onBoard.2
  have bounds : 15≤y₀ ∧ y₀<n-15 ∧ coordinate n s x₀<15 := by
    cases s <;> simp [locate,topStrip] at zone <;> simp [coordinate,xb,yb] <;>
      split_ifs at zone <;> simp_all <;> omega
  have samePoint : frame n s false (coordinate n s x₀,y₀)=(x₀,y₀) := by
    change (coordinate n s (coordinate n s x₀),y₀)=(x₀,y₀)
    rw [coord_inv]
  refine ⟨y₀,coordinate n s x₀,bounds.1,bounds.2.1,bounds.2.2,samePoint.symm ▸ hole,?_⟩
  let G := mapPacking (frame n s false) F
  let G' := mapPacking swapPoint G
  have left (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) G' (x,y) ↔ pattern (PentominoOrdinaryFrontier.transposeType a) x y :=
    (transposed_defect G x y).trans ((framed_defect s false F _).trans
      ((A y hy x hx).trans (transposed_pattern av x y)))
  have right (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) G' (n-1-x,y) ↔ pattern (PentominoOrdinaryFrontier.transposeType b) x y := by
    have e : frame n s false (y,n-1-x)=frame n s true (y,x) := by simp [frame,coordinate,show x<n by omega]
    rw [transposed_defect,framed_defect,e]
    exact (B y hy x hx).trans (transposed_pattern bv x y)
  have bound (p : Nat) (pv : p<4) : PentominoOrdinaryFrontier.transposeType p<4 := by
    unfold PentominoOrdinaryFrontier.transposeType; split <;> omega
  apply ordinary_mark large zero (bound a av) (bound b bv) bounds.1 bounds.2.1 bounds.2.2
    (transpose_packing (framed_packing s false pack)) left right
  intro x lo hi y hy
  have whereAt := (clean_side_location large s false lo hi hy).2
  rw [transposed_defect,framed_defect]
  have single : defect (n:=n) F (frame n s false (y,x)) ↔ frame n s false (y,x)=(x₀,y₀) := by
    constructor
    · intro h
      have hs : frame n s false (y,x)∈zoneHoles n (BoardHoles n F) (topStrip s) := Finset.mem_filter.mpr ⟨h,whereAt⟩
      simpa only [unique,Finset.mem_singleton] using hs
    · intro eq
      rw [eq]
      exact hole
  rw [single]
  change (coordinate n s y,x)=(x₀,y₀) ↔ x=y₀ ∧ y=coordinate n s x₀
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨hb,by rw [←ha,coord_inv]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨coord_inv n s x₀,rfl⟩

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.tagged_vertical
#print axioms PentominoPhysicalZones.tagged_horizontal
