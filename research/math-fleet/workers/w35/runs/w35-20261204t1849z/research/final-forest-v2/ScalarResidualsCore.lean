import Lean
namespace ForestScalarRegression

set_option maxHeartbeats 1000000 in
theorem gamma2_residual {M r s X : Rat}
    (hu : (M + 1) * r * s * (X * 16 + 1) = 125 * M / 64 * (X * 16 + 1))
    (hv : (M + 1) * ((X * 16 + 1) * r) * s = (M + 1) * (X * 25) * s) :
    s * (4 * (X * 16) * (M + 1)) = 5 * (X * 16 + 1) * M := by
  grind

set_option maxHeartbeats 1000000 in
theorem gamma3_residual {M r s X : Rat}
    (hu : (M + 1) * r * s * (X * 64 + 1) = 125 * M / 64 * (X * 64 + 1))
    (hv : (M + 1) * ((X * 64 + 1) * r) * s = (M + 1) * (X * 125) * s) :
    s * (X * 64 * (M + 1)) = (X * 64 + 1) * M := by
  grind

#print axioms gamma2_residual
#print axioms gamma3_residual
end ForestScalarRegression
