import Std

namespace ShortBasisBound

/-- The sign-cube mean and the sum of the 35 four-coordinate inequalities.
Here R is the weight outside the chosen projective basis. -/
theorem outside_weight (r w3 w4 w5 w6 w7 g : Int)
    (n3 : 0 ≤ w3) (_n4 : 0 ≤ w4) (n5 : 0 ≤ w5)
    (n6 : 0 ≤ w6) (n7 : 0 ≤ w7)
    (total : r = w3 + w4 + w5 + w6 + w7)
    (mean : g = 24*r - 1536 - 8*w3 - 4*w5 - 2*w6 - 3*w7)
    (positive : 0 ≤ g)
    (fourier : 24*w4 ≤ 35*g + 60*w5 + 90*w6 + 105*w7) :
    66 ≤ r := by
  apply Classical.byContradiction
  intro bad
  have lo : 64 ≤ r := by omega
  have hi : r ≤ 65 := by omega
  by_cases eq : r = 64
  · omega
  · have eq65 : r = 65 := by omega
    have budget : 2*w6 + 3*w7 ≤ 24 := by omega
    have bound : 44*w6 + 24*w7 ≤ 528 := by omega
    omega

theorem basis_weight (basis outside : Int) (total : basis + outside = 108)
    (bound : 66 ≤ outside) : basis ≤ 42 := by omega

/-- With eighteen equal weights, equality at any occupied four-set forces
all other coordinates into the three displayed size distributions. -/
theorem eighteen_equality (n3 n5 n6 n7 : Int)
    (a : 0 ≤ n3) (_b : 0 ≤ n5) (_c : 0 ≤ n6) (d : 0 ≤ n7)
    (mean : 8*n3 + 4*n5 + 2*n6 + 3*n7 ≤ 8)
    (fourier : 24 ≤ 8 - 8*n3 - 4*n5 - 2*n6 - 3*n7 + 12*n5 + 6*n6 + 3*n7) :
    n3 = 0 ∧ n7 = 0 ∧ 2*n5 + n6 = 4 := by omega

end ShortBasisBound

#print axioms ShortBasisBound.outside_weight
#print axioms ShortBasisBound.basis_weight
#print axioms ShortBasisBound.eighteen_equality
