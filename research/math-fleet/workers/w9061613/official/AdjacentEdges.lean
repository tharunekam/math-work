import MixedFourEdge
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoOrdinaryFrontier PentominoShallowDiagonal

theorem one_mixed_direction {n i q : Nat} (large : 30≤n) (iv : i<576) (qv : q<4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (s t : Bool)
    (A : ∀ x<15, ∀ y<15, defect (n:=n) F (frame n s t (x,y)) ↔ (x,y)∈triple i)
    (B : matches (n:=n) F (!s) t q)
    (clear : (zoneHoles n (BoardHoles n F) (sideStrip t)).card=0) :
    (flag (projection i false) (n%6)).testBit q=true ∧ ¬(i=434 ∧ q=3) := by
  let G := mapPacking (frame n s t) F
  have near (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) G (x,y) ↔ (x,y)∈triple i := (framed_defect s t F _).trans (A x hx y hy)
  have far (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
      defect (n:=n) G (n-1-x,y) ↔ pattern q x y := by
    have eq : frame n s t (n-1-x,y)=frame n (!s) t (x,y) := by
      simp [frame,coord_flip (n:=n) s (by omega : x<n)]
    rw [framed_defect,eq]
    exact B x hx y hy
  have edge (x : Nat) (lo : 15≤x) (hi : x<n-15) (y : Nat) (hy : y<15) : ¬defect (n:=n) G (x,y) :=
    fun h => zone_zero clear (clean_side_location large s t lo hi hy).1 ((framed_defect s t F _).mp h)
  constructor
  · exact shallow_side large iv qv (framed_packing s t pack) false near far edge
  · rintro ⟨rfl,rfl⟩
    exact mixed_434 large (framed_packing s t pack) near far (fun x lo hi y hy=>edge x lo hi y (by omega))

theorem horizontal_doubles {n p q : Nat} (large : 30≤n) (pv : p<4) (qv : q<4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (s t : Bool)
    (A : matches (n:=n) F s t p) (B : matches (n:=n) F s (!t) q)
    (clear : (zoneHoles n (BoardHoles n F) (topStrip s)).card=0) :
    allowed (n%6) (transposeType p) (transposeType q)=true := by
  obtain ⟨cert,seams⟩ := dictionary_certificates all_certificates
  let G := mapPacking (frame n s t) F
  have bound (j : Nat) (b : j<4) : transposeType j<4 := by unfold transposeType; split <;> omega
  apply side_relation large (bound p pv) (bound q qv) (transpose_packing (framed_packing s t pack))
    bucket (by decide) cert seams (fun _ h=>origin h)
  · intro x hx y hy
    exact (transposed_defect G x y).trans ((framed_defect s t F _).trans
      ((A y hy x hx).trans (transposed_pattern pv x y)))
  · intro x hx y hy
    have eq : frame n s t (y,n-1-x)=frame n s (!t) (y,x) := by
      simp [frame,coord_flip (n:=n) t (by omega : x<n)]
    rw [transposed_defect,framed_defect,eq]
    exact (B y hy x hx).trans (transposed_pattern qv x y)
  · intro x lo hi y hy hit
    exact zone_zero clear (clean_side_location large s t lo hi hy).2
      ((framed_defect s t F _).mp ((transposed_defect G x y).mp hit))

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.one_mixed_direction
#print axioms PentominoPhysicalZones.horizontal_doubles
