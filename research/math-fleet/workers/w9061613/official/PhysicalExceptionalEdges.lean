import TenEdgeExceptions
import MixedFourEdge
import ProjectedCornerEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (pattern)

private theorem near10 : ∀ (j : Fin 3) (x : Fin 15) (y : Fin 10), (x.val,y.val)∈triple (PentominoTenEdge.corner j) ↔
    (PentominoTenEdge.near j x.val).testBit y.val=true := by decide +kernel
private theorem far10 : ∀ (x : Fin 15) (y : Fin 10), pattern 3 x.val y.val ↔
    (PentominoTenEdge.far x.val).testBit y.val=true := by decide +kernel

theorem forbidden_ten_edge (j : Fin 3) {n : Nat} (large : 30≤n) {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (A : ∀ x<15, ∀ y<15, defect (n:=n) F (x,y) ↔ (x,y)∈triple (PentominoTenEdge.corner j))
    (B : ∀ x<15, ∀ y<15, defect (n:=n) F (n-1-x,y) ↔ pattern 3 x y)
    (clear : ∀ x, 15≤x → x<n-15 → ∀ y<10, ¬defect (n:=n) F (x,y)) : False := by
  have tail (x : Nat) (lower : n-15≤x) (upper : x<n-4) (y : Nat) (hy : y<10) : ¬defect (n:=n) F (x,y) := by
    have nearFar : n-1-x<15 ∧ 4≤n-1-x := by omega
    have same : n-1-(n-1-x)=x := by omega
    have classified := B (n-1-x) nearFar.1 y (by omega)
    rw [same] at classified
    exact fun hole=>pattern_outside nearFar.2 (classified.mp hole)
  obtain ⟨L,R,z,w,path,back,join⟩ := paired_physical_walks (d:=10) (k:=n-6) (f:=4)
    (by omega) (by omega) pack (PentominoTenEdge.near j) PentominoTenEdge.far (by
      intro x hx
      apply mask_of_pattern _ (by unfold PentominoTenEdge.near; repeat' split <;> decide)
      intro y hy
      by_cases localX : x<15
      · exact (A x localX y (by omega)).trans (near10 j ⟨x,localX⟩ ⟨y,hy⟩)
      · have clean : ¬defect (n:=n) F (x,y) := by
          by_cases middle : x<n-15
          · exact clear x (by omega) middle y hy
          · exact tail x (by omega) (by omega) y hy
        have e : x≠0 ∧ x≠2 ∧ x≠3 ∧ x≠6 ∧ x≠9 := by omega
        simp [PentominoTenEdge.near,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2,clean]) (by
      intro x hx
      apply mask_of_pattern _ (by unfold PentominoTenEdge.far; repeat' split <;> decide)
      intro y hy
      exact (B x (by omega) y (by omega)).trans (far10 ⟨x,by omega⟩ ⟨y,hy⟩)) (by
      intro x h y hy
      apply tail x _ _ y hy <;> rcases h with e|e <;> omega)
  exact PentominoTenEdge.no_walk j (by omega) (PentominoTenEdge.periodic_reach j L z path)
    (PentominoTenEdge.reaches R w back) join

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.forbidden_ten_edge
