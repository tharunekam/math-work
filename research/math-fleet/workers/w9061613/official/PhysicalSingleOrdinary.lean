import SingleOrdinaryEdge
import MixedFourEdge
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (pattern)
open PentominoSingleEdge (pairMask)

private theorem pair_bits : ∀ (x : Fin 15) (y : Fin 5), pattern 1 x.val y.val ↔
    (pairMask x.val).testBit y.val=true := by decide +kernel

theorem physical_single_one {n i j : Nat} (large : 30≤n) (phase : n%6=4)
    {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (A : ∀ x<15,∀ y<15,defect (n:=n) F (x,y) ↔ pattern 1 x y)
    (B : ∀ x<15,∀ y<15,defect (n:=n) F (n-1-x,y) ↔ pattern 1 x y)
    (lo : 15≤i) (hi : i<n-15)
    (only : ∀ x,15≤x→x<n-15→∀ y<5,defect (n:=n) F (x,y) ↔ x=i ∧ y=j) : False := by
  have tail (x : Nat) (lower : n-15≤x) (upper : x<n-4) (y : Nat) (hy : y<5) : ¬defect (n:=n) F (x,y) := by
    have nearFar : n-1-x<15 ∧ 4≤n-1-x := by omega
    have same : n-1-(n-1-x)=x := by omega
    have classified := B (n-1-x) nearFar.1 y (by omega)
    rw [same] at classified
    exact fun hole=>pattern_outside nearFar.2 (classified.mp hole)
  obtain ⟨L,R,z,w,path,back,join⟩ := paired_physical_walks (d:=5) (k:=n-6) (f:=4)
    (by omega) (by omega) pack (fun k=>if k=i ∧ j<5 then 2^j else pairMask k) pairMask (by
      intro x hx
      by_cases special : x=i ∧ j<5
      · rw [if_pos special]
        apply mask_of_pattern _ (Nat.pow_lt_pow_right (by decide : 1<2) special.2)
        intro y hy
        rw [only x (by omega) (by omega) y hy]
        simp [special.1,Nat.testBit_two_pow,eq_comm]
      · rw [if_neg special]
        apply mask_of_pattern _ (by unfold pairMask; split <;> decide)
        intro y hy
        by_cases left : x<15
        · exact (A x left y (by omega)).trans (pair_bits ⟨x,left⟩ ⟨y,hy⟩)
        · have clear : ¬defect (n:=n) F (x,y) := by
            by_cases middle : x<n-15
            · intro h
              obtain ⟨xx,yy⟩ := (only x (by omega) middle y hy).mp h
              exact special ⟨xx,by omega⟩
            · exact tail x (by omega) (by omega) y hy
          have e : x≠0 ∧ x≠2 := by omega
          simp [pairMask,e.1,e.2,clear]) (by
      intro x hx
      apply mask_of_pattern _ (by unfold pairMask; split <;> decide)
      intro y hy
      exact (B x (by omega) y (by omega)).trans (pair_bits ⟨x,by omega⟩ ⟨y,hy⟩)) (by
      intro x h y hy
      apply tail x _ _ y hy <;> rcases h with e|e <;> omega)
  exact PentominoSingleEdge.no_single large phase lo L R z w path back join

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.physical_single_one
