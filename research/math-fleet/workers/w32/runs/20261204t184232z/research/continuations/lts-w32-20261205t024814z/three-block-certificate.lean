
namespace Fleet661

/-- A sparse finite witness whose complete cross norms use three separated
split-prime blocks, without a common rational prime divisor. -/
def threeBlockSixA : Finset (ℤ × ℤ) :=
  {(1,13), (1,15), (3,13), (12,2), (12,4), (10,4)}

def threeBlockSixB : Finset (ℤ × ℤ) :=
  {(0,3), (13,14), (2,3), (2,5), (11,12), (11,14)}

theorem threeBlockSix_certificate :
    threeBlockSixA.card = 6 ∧ threeBlockSixB.card = 6 ∧
    Disjoint threeBlockSixA threeBlockSixB ∧
    integerCrossPalette threeBlockSixA threeBlockSixB = {65,101,109,145} := by
  decide

theorem threeBlockSix_actual_count :
    (Erdos661.crossDistanceSet (threeBlockSixA.image integerPlanePoint)
      (threeBlockSixB.image integerPlanePoint)).card = 4 := by
  rw [integer_crossDistanceSet_card, threeBlockSix_certificate.2.2.2]
  decide

theorem minimalCrossDistances_6_le_4 :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 6 ≤ 4 := by
  obtain ⟨ha,hb,hab,hs⟩ := threeBlockSix_certificate
  have h := minimalCrossDistances_le_integerCrossPalette 6 threeBlockSixA threeBlockSixB
    ha.ge hb.ge hab
  rw [hs] at h
  exact h.trans (by decide)

end Fleet661
