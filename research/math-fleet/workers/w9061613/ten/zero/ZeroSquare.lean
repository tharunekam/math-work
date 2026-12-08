import ZeroPhysicalEdge
namespace PentominoZeroEdge
open OMA.S_oeis_a214294
open PentominoShallowDiagonal (Cell)
open PentominoPhysical PentominoHoleExclusions
open PentominoPhysicalZones (zoneHoles sideStrip topStrip clean_side_location zone_zero)

theorem vertical_direct {n a b d : Nat} (size : n=60 ∨ (90≤n ∧ n%6=0)) (db : d≤15)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (s t : Bool)
    (A : matches (n:=n) F s t a) (B : matches (n:=n) F (!s) t b)
    (clear : (zoneHoles n (BoardHoles n F) (sideStrip t)).card=0) (hit : record d a b=true) : False := by
  have large : 30≤n := by rcases size with rfl|⟨h,_⟩ <;> omega
  apply physical_impossible size db hit (framed_packing s t pack)
  · intro x hx y hy
    exact (framed_defect s t F _).trans (A x hx y hy)
  · intro x hx y hy
    have e : frame n s t (n-1-x,y)=frame n (!s) t (x,y) := by
      simp [frame,coord_flip (n:=n) s (by omega : x<n)]
    rw [framed_defect,e]
    exact B x hx y hy
  · intro x lo hi y hy h
    exact zone_zero clear (clean_side_location large s t lo hi hy).1 ((framed_defect s t F _).mp h)

theorem horizontal_direct {n a b d : Nat} (size : n=60 ∨ (90≤n ∧ n%6=0)) (db : d≤15) (av : a<580) (bv : b<580)
    {F : Finset (Finset Cell)} (pack : IsPacking n F) (s t : Bool)
    (A : matches (n:=n) F s t a) (B : matches (n:=n) F s (!t) b)
    (clear : (zoneHoles n (BoardHoles n F) (topStrip s)).card=0)
    (hit : record d (transposed a) (transposed b)=true) : False := by
  have large : 30≤n := by rcases size with rfl|⟨h,_⟩ <;> omega
  let G := mapPacking (frame n s t) F
  apply physical_impossible size db hit (transpose_packing (framed_packing s t pack))
  · intro x hx y hy
    exact (transposed_defect G x y).trans ((framed_defect s t F _).trans ((A y hy x hx).trans
      ((transpose_rules ⟨a,av⟩).2 ⟨x,hx⟩ ⟨y,hy⟩).symm))
  · intro x hx y hy
    have e : frame n s t (y,n-1-x)=frame n s (!t) (y,x) := by
      simp [frame,coord_flip (n:=n) t (by omega : x<n)]
    rw [transposed_defect,framed_defect,e]
    exact (B y hy x hx).trans (((transpose_rules ⟨b,bv⟩).2 ⟨x,hx⟩ ⟨y,hy⟩).symm)
  · intro x lo hi y hy h
    exact zone_zero clear (clean_side_location large s t lo hi hy).2
      ((framed_defect s t F _).mp ((transposed_defect G x y).mp h))

def blockedSquare (a b c d : Nat) :=
  ((blocks a c || blocks b d) || blocks (transposed a) (transposed b)) || blocks (transposed c) (transposed d)

theorem square_clear {n a b c d : Nat} (size : n=60 ∨ (90≤n ∧ n%6=0)) (av : a<580) (bv : b<580) (cv : c<580)
    (dv : d<580) (cert : ∀ i : Fin 92,groupCheck (group i.val)=true)
    {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (A : matches (n:=n) F false false a) (B : matches (n:=n) F false true b)
    (C : matches (n:=n) F true false c) (D : matches (n:=n) F true true d)
    (west : (zoneHoles n (BoardHoles n F) .west).card=0) (east : (zoneHoles n (BoardHoles n F) .east).card=0)
    (north : (zoneHoles n (BoardHoles n F) .north).card=0) (south : (zoneHoles n (BoardHoles n F) .south).card=0) :
    blockedSquare a b c d≠true := by
  intro h
  simp only [blockedSquare,Bool.or_eq_true] at h
  rcases h with ((w|e)|top)|bottom
  · obtain ⟨k,bound,hf|hr⟩ := from_block cert w
    · exact vertical_direct size bound pack false false A C west hf
    · exact vertical_direct size bound pack true false C A west hr
  · obtain ⟨k,bound,hf|hr⟩ := from_block cert e
    · exact vertical_direct size bound pack false true B D east hf
    · exact vertical_direct size bound pack true true D B east hr
  · obtain ⟨k,bound,hf|hr⟩ := from_block cert top
    · exact horizontal_direct size bound av bv pack false false A B north hf
    · exact horizontal_direct size bound bv av pack false true B A north hr
  · obtain ⟨k,bound,hf|hr⟩ := from_block cert bottom
    · exact horizontal_direct size bound cv dv pack true false C D south hf
    · exact horizontal_direct size bound dv cv pack true true D C south hr

end PentominoZeroEdge
#print axioms PentominoZeroEdge.square_clear
