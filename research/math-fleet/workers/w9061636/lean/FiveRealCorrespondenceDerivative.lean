import FiveRealCorrespondenceScaled

namespace BealCM.RealCorrespondence

section Integral
variable {R : Type*} [CommRing R]

theorem real_root_tame_uniformizer (zeta u : R)
    (cyclotomic : zeta ^ 4 + zeta ^ 3 + zeta ^ 2 + zeta + 1 = 0)
    (uniformizer : u ^ 2 = zeta - 1) :
    1 + 2 * (zeta + zeta ^ 4) = u ^ 4 * zeta * (zeta + 1) := by
  rw [real_root_uniformizer_factor zeta cyclotomic, ← uniformizer]
  ring

theorem cyclotomic_five_uniformizer (zeta u : R)
    (cyclotomic : zeta ^ 4 + zeta ^ 3 + zeta ^ 2 + zeta + 1 = 0)
    (uniformizer : u ^ 2 = zeta - 1) :
    5 * (zeta * (zeta ^ 2 - zeta + 1)) = -(u ^ 8) := by
  have identity : 5 * (zeta * (zeta ^ 2 - zeta + 1)) = -(zeta - 1) ^ 4 := by
    linear_combination cyclotomic
  rw [← uniformizer] at identity
  convert identity using 1 <;> ring

def freyDerivativeFactor (A B beta x fiveFactor u : R) : R :=
  fiveFactor * (-6 * B + 3 * beta ^ 5 * u ^ 2 * x +
    6 * beta ^ 5 * u ^ 4 * x ^ 2 + 6 * beta ^ 5 * u ^ 6 * x ^ 3 +
    3 * beta ^ 5 * u ^ 8 * x ^ 4 + 3 * A * (beta + u ^ 2 * beta * x) ^ 2) +
    3 * beta ^ 5 * u ^ 2 * x ^ 5

theorem frey_derivative_scaled (A B beta x fiveFactor u : R)
    (branch : beta ^ 5 = -12 * B)
    (five : (5 : R) = u ^ 8 * fiveFactor) :
    3 * (beta + u ^ 2 * beta * x) ^ 5 +
      15 * A * (beta + u ^ 2 * beta * x) ^ 2 + 6 * B =
        u ^ 8 * freyDerivativeFactor A B beta x fiveFactor u := by
  dsimp [freyDerivativeFactor]
  linear_combination 3 * branch +
    (-6 * B + 3 * beta ^ 5 * u ^ 2 * x +
      6 * beta ^ 5 * u ^ 4 * x ^ 2 + 6 * beta ^ 5 * u ^ 6 * x ^ 3 +
      3 * beta ^ 5 * u ^ 8 * x ^ 4 +
      3 * A * (beta + u ^ 2 * beta * x) ^ 2) * five

end Integral

theorem real_root_quotient_residue
    {R k : Type*} [CommRing R] [CommRing k]
    (red : R →+* k) (zeta : R) (specialization : red zeta = 1) :
    red (zeta * (zeta + 1)) = 2 := by
  simp [specialization, map_ofNat]

#print axioms real_root_tame_uniformizer
#print axioms cyclotomic_five_uniformizer
#print axioms frey_derivative_scaled
#print axioms real_root_quotient_residue

end BealCM.RealCorrespondence
