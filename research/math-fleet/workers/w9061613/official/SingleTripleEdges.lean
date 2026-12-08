import AdjacentEdges
import PhysicalExceptionalEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoOrdinaryFrontier PentominoShallowDiagonal

theorem vertical_doubles {n p q : Nat} (large : 30≤n) (pv : p<4) (qv : q<4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (s t : Bool)
    (A : matches (n:=n) F s t p) (B : matches (n:=n) F (!s) t q)
    (clear : (zoneHoles n (BoardHoles n F) (sideStrip t)).card=0) :
    allowed (n%6) p q=true := by
  obtain ⟨cert,seams⟩ := dictionary_certificates all_certificates
  apply side_relation large pv qv (framed_packing s t pack) bucket (by decide) cert seams (fun _ h=>origin h)
  · intro x hx y hy
    exact (framed_defect s t F _).trans (A x hx y hy)
  · intro x hx y hy
    have eq : frame n s t (n-1-x,y)=frame n (!s) t (x,y) := by
      simp [frame,coord_flip (n:=n) s (by omega : x<n)]
    rw [framed_defect,eq]
    exact B x hx y hy
  · intro x lo hi y hy h
    exact zone_zero clear (clean_side_location large s t lo hi hy).1 ((framed_defect s t F _).mp h)

private theorem transposed_pair1 : ∀ (x y : Fin 15), (y.val,x.val)∈triple 108 ↔
    (x.val,y.val)∈triple (PentominoTenEdge.corner 0) := by decide +kernel
private theorem transposed_pair2 : ∀ (x y : Fin 15), (y.val,x.val)∈triple 448 ↔
    (x.val,y.val)∈triple (PentominoTenEdge.corner 1) := by decide +kernel

/-- These four pairs of bad endpoint types apply whenever the two strips
incident to the triple corner are clear. -/
theorem one_triple_exceptions {n i b c : Nat} (large : 30≤n) (iv : i<576) (bv : b<4) (cv : c<4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (A : ∀ x<15, ∀ y<15, defect (n:=n) F (frame n false false (x,y)) ↔ (x,y)∈triple i)
    (B : matches (n:=n) F false true b) (C : matches (n:=n) F true false c)
    (west : (zoneHoles n (BoardHoles n F) .west).card=0)
    (north : (zoneHoles n (BoardHoles n F) .north).card=0) :
    ¬((i=220 ∨ i=572) ∧ c=3) ∧ ¬((i=108 ∨ i=448) ∧ b=2) := by
  have clean (x : Nat) (lo : 15≤x) (hi : x<n-15) (y : Nat) (hy : y<10) :
      ¬defect (n:=n) F (x,y) ∧ ¬defect (n:=n) F (y,x) := by
    have h := clean_side_location large false false lo hi (by omega : y<15)
    exact ⟨zone_zero west h.1,zone_zero north h.2⟩
  constructor
  · rintro ⟨alt,rfl⟩
    have far (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
        defect (n:=n) F (n-1-x,y) ↔ pattern 3 x y := by
      simpa [frame,coordinate,show x<n by omega] using C x hx y hy
    rcases alt with rfl|rfl
    · exact forbidden_ten_edge 0 large pack A far (fun x lo hi y hy=>(clean x lo hi y hy).1)
    · exact forbidden_ten_edge 1 large pack A far (fun x lo hi y hy=>(clean x lo hi y hy).1)
  · rintro ⟨alt,rfl⟩
    have far (x : Nat) (hx : x<15) (y : Nat) (hy : y<15) :
        defect (n:=n) (mapPacking swapPoint F) (n-1-x,y) ↔ pattern 3 x y := by
      rw [transposed_defect]
      have marked := B y hy x hx
      simpa [frame,coordinate,show x<n by omega] using marked.trans (transposed_pattern (by decide : 2<4) x y)
    have straight (x : Nat) (lo : 15≤x) (hi : x<n-15) (y : Nat) (hy : y<10) :
        ¬defect (n:=n) (mapPacking swapPoint F) (x,y) :=
      fun h=>(clean x lo hi y hy).2 ((transposed_defect F x y).mp h)
    rcases alt with rfl|rfl
    · apply forbidden_ten_edge 0 large (transpose_packing pack) _ far straight
      intro x hx y hy
      exact (transposed_defect F x y).trans ((A y hy x hx).trans (transposed_pair1 ⟨x,hx⟩ ⟨y,hy⟩))
    · apply forbidden_ten_edge 1 large (transpose_packing pack) _ far straight
      intro x hx y hy
      exact (transposed_defect F x y).trans ((A y hy x hx).trans (transposed_pair2 ⟨x,hx⟩ ⟨y,hy⟩))

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.vertical_doubles
#print axioms PentominoPhysicalZones.one_triple_exceptions
