import ZeroGroups
import PhysicalExceptionalEdges
namespace PentominoZeroEdge
open OMA.S_oeis_a214294
open PentominoShallowDiagonal (Cell)
open PentominoPhysical

def matches {n : Nat} (F : Finset (Finset Cell)) (s t : Bool) (i : Nat) :=
  ∀ x<15,∀ y<15,defect (n:=n) F (frame n s t (x,y)) ↔ (x,y)∈catalogue i

theorem same_mask {d i x : Nat} (H : Cell→Prop)
    (agree : ∀ y<d,H (x,y) ↔ x<15 ∧ (x,y)∈catalogue i) : rowMask d x H=row d i x := by
  apply Nat.eq_of_testBit_eq
  intro y
  have eq : (rowMask d x H).testBit y=true ↔ (row d i x).testBit y=true := by
    rw [rowMask_bit]
    by_cases inside : y<d
    · rw [and_iff_right inside,agree y inside]
      by_cases early : x<15
      · simpa [early] using (bit (i:=i) early inside).symm
      · simp [row,early]
    · by_cases e : x<15 <;> simp [row,e,PentominoSector18.Encode.gather_bit,inside]
  cases (rowMask d x H).testBit y <;> cases (row d i x).testBit y <;> simp_all

theorem physical_impossible {n d a b : Nat} (size : n=60 ∨ (90≤n ∧ n%6=0)) (db : d≤15)
    (witness : record d a b=true) {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (near : ∀ x<15,∀ y<15,defect (n:=n) F (x,y) ↔ (x,y)∈catalogue a)
    (far : ∀ x<15,∀ y<15,defect (n:=n) F (n-1-x,y) ↔ (x,y)∈catalogue b)
    (clear : ∀ x,15≤x→x<n-15→∀ y<15,¬defect (n:=n) F (x,y)) : False := by
  have wide : 60≤n := by rcases size with rfl|⟨h,_⟩ <;> omega
  obtain ⟨L,R,lz,rz,left,right,seam⟩ := paired_physical_walks (d:=d) (k:=n-17) (f:=15)
    (by omega) (by omega) pack (row d a) (row d b) (by
      intro x hx
      apply same_mask
      intro y hy
      by_cases early : x<15
      · simpa only [early,true_and] using near x early y (by omega)
      · simp [early,clear x (by omega) (by omega) y (by omega)]) (by
      intro x hx
      apply same_mask
      intro y hy
      simpa only [hx,true_and] using far x hx y (by omega)) (by
      intro x which y hy
      apply clear x _ _ y (by omega) <;> rcases which with eq|eq <;> omega)
  exact eliminate_walks size witness L R lz rz left right seam

end PentominoZeroEdge
#print axioms PentominoZeroEdge.physical_impossible
