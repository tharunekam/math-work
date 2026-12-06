import W51ResetDeficit

/-! Physical lower witnesses for eleven and twelve steps, together
with the exact upper-bound obligation for the eleven-step mask. -/
namespace W51.LongerResetBlocks
open W51.ResetPathExact W51.ResetExtremalCost W51.ResetDeficit

theorem concrete : elapsed 2757974879637829 11=95 ∧
    elapsed 399317355043246405 12=104 := by decide +kernel

theorem exact_of_monitor (M : Monitor 11 3) (all : Checked M) :
    maximum 11=95 ∧ maximum 12=104 := by
  have formula := elapsed_identity (witness 11) 11
  have absent := excluded M all (witness 11)
  have hi : maximum 11≤95 := by
    change elapsed (witness 11) 11≤95
    omega
  have low11 := upper 2757974879637829 11
  have low12 := upper 399317355043246405 12
  have known := concrete
  have joined := subadditive 11 1
  change maximum 12≤maximum 11+maximum 1 at joined
  have first := first_three.1
  omega

#print axioms concrete
#print axioms exact_of_monitor
end W51.LongerResetBlocks
