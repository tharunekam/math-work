import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2
import OddResidualContext
import SiblingsLinked

/-! Research assembly for H3 of the next-prime split by @alanaut24.
The W43 linked checker must be built with all 97 archived P13 data modules.
The decimal constant in the support bridge restores 23, 137 and 547. -/
namespace MathFleet.W99

theorem leaf13 :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2.H3 := by
  intro a P _ha hlarge hP E _floor hmod hcover hnext
  have ha : 256 ≤ a := Nat.le_trans (by decide : 256 ≤ 2 ^ 80) (Nat.le_of_lt hlarge)
  have hodd : a % 2 = 1 := by omega
  obtain ⟨C, st⟩ := odd_next_thirteen ha hodd hP E hcover hnext
  exact SevenHigh.RealSiblings.P13C0.excluded C st

end MathFleet.W99

#print axioms MathFleet.W99.leaf13
