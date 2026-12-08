import SevenEdge434
import ProjectedCornerEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical PentominoShallowDiagonal
open PentominoOrdinaryFrontier (pattern)

private theorem near7 : ∀ (x : Fin 15) (y : Fin 7), (x.val,y.val)∈triple 434 ↔
    (PentominoFourEdge.near x.val).testBit y.val=true := by decide +kernel
private theorem far7 : ∀ (x : Fin 15) (y : Fin 7), pattern 3 x.val y.val ↔
    (PentominoFourEdge.far x.val).testBit y.val=true := by decide +kernel

theorem mask_of_pattern {d x w : Nat} (H : Cell→Prop) (hw : w<2^d)
    (agree : ∀ y<d, H (x,y) ↔ w.testBit y=true) : rowMask d x H=w := by
  apply Nat.eq_of_testBit_eq
  intro y
  by_cases small : y<d
  · have eq : (rowMask d x H).testBit y=true ↔ w.testBit y=true := by
      rw [rowMask_bit,and_iff_right small]
      exact agree y small
    cases (rowMask d x H).testBit y <;> cases w.testBit y <;> simp_all
  · have lo : 2^d≤2^y := Nat.pow_le_pow_right (by decide) (by omega)
    have bit := Nat.testBit_lt_two_pow (lt_of_lt_of_le hw lo)
    classical
    simp [rowMask,PentominoSector18.Encode.gather_bit,small,bit]

theorem mixed_434 {n : Nat} (large : 30≤n) {F : Finset (Finset Cell)} (pack : IsPacking n F)
    (A : ∀ x<15, ∀ y<15, defect (n:=n) F (x,y) ↔ (x,y)∈triple 434)
    (B : ∀ x<15, ∀ y<15, defect (n:=n) F (n-1-x,y) ↔ pattern 3 x y)
    (clear : ∀ x, 15≤x → x<n-15 → ∀ y<7, ¬defect (n:=n) F (x,y)) : False := by
  have tail (x : Nat) (lower : n-15≤x) (upper : x<n-4) (y : Nat) (hy : y<7) : ¬defect (n:=n) F (x,y) := by
    have nearFar : n-1-x<15 ∧ 4≤n-1-x := by omega
    have same : n-1-(n-1-x)=x := by omega
    have classified := B (n-1-x) nearFar.1 y (by omega)
    rw [same] at classified
    exact fun hole=>pattern_outside nearFar.2 (classified.mp hole)
  obtain ⟨L,R,z,w,path,back,join⟩ := paired_physical_walks (d:=7) (k:=n-6) (f:=4)
    (by omega) (by omega) pack PentominoFourEdge.near PentominoFourEdge.far (by
      intro x hx
      apply mask_of_pattern _ (by unfold PentominoFourEdge.near; repeat' split <;> decide)
      intro y hy
      by_cases localX : x<15
      · exact (A x localX y (by omega)).trans (near7 ⟨x,localX⟩ ⟨y,hy⟩)
      · have clean : ¬defect (n:=n) F (x,y) := by
          by_cases middle : x<n-15
          · exact clear x (by omega) middle y hy
          · exact tail x (by omega) (by omega) y hy
        have e : x≠0 ∧ x≠9 ∧ x≠6 := by omega
        simp [PentominoFourEdge.near,e.1,e.2.1,e.2.2,clean]) (by
      intro x hx
      apply mask_of_pattern _ (by unfold PentominoFourEdge.far; repeat' split <;> decide)
      intro y hy
      exact (B x (by omega) y (by omega)).trans (far7 ⟨x,by omega⟩ ⟨y,hy⟩)) (by
      intro x h y hy
      apply tail x _ _ y hy <;> rcases h with e|e <;> omega)
  exact PentominoFourEdge.no_walk (by omega) (PentominoFourEdge.periodic_reach L z path)
    (PentominoFourEdge.reaches R w back) join

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.mixed_434
