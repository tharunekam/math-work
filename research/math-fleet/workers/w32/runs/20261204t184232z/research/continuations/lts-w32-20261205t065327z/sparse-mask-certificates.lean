
namespace Fleet661

/-- A primitive two-block witness from the square search. -/
def sparseTwoHitFourA : Finset (ℤ × ℤ) :=
  {(0,2), (1,1), (29,31), (30,30)}

def sparseTwoHitFourB : Finset (ℤ × ℤ) :=
  {(7,24), (8,23), (22,9), (23,8)}

theorem sparseTwoHitFour_certificate :
    sparseTwoHitFourA.card = 4 ∧ sparseTwoHitFourB.card = 4 ∧
    Disjoint sparseTwoHitFourA sparseTwoHitFourB ∧
    integerCrossPalette sparseTwoHitFourA sparseTwoHitFourB = {505,533,565} := by
  decide

theorem sparseTwoHitFour_actual_count :
    (Erdos661.crossDistanceSet (sparseTwoHitFourA.image integerPlanePoint)
      (sparseTwoHitFourB.image integerPlanePoint)).card = 3 := by
  rw [integer_crossDistanceSet_card, sparseTwoHitFour_certificate.2.2.2]
  decide

theorem sparseTwoHitFour_primitive :
    Nat.gcd 505 (Nat.gcd 533 565) = 1 := by
  decide

/-- An odd-population witness from the nonsymmetric square search. -/
def sparseTwoHitFiveA : Finset (ℤ × ℤ) :=
  {(0,16), (4,4), (4,28), (16,16), (20,16)}

def sparseTwoHitFiveB : Finset (ℤ × ℤ) :=
  {(23,0), (23,32), (27,0), (27,32), (32,5)}

theorem sparseTwoHitFive_certificate :
    sparseTwoHitFiveA.card = 5 ∧ sparseTwoHitFiveB.card = 5 ∧
    Disjoint sparseTwoHitFiveA sparseTwoHitFiveB ∧
    integerCrossPalette sparseTwoHitFiveA sparseTwoHitFiveB =
      {265,305,377,545,785,985,1145,1313} := by
  decide

theorem sparseTwoHitFive_actual_count :
    (Erdos661.crossDistanceSet (sparseTwoHitFiveA.image integerPlanePoint)
      (sparseTwoHitFiveB.image integerPlanePoint)).card = 8 := by
  rw [integer_crossDistanceSet_card, sparseTwoHitFive_certificate.2.2.2]
  decide

end Fleet661
