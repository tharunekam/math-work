import PrimeWindows
import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1
import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R1

/-! The exact canonical primorial window and prime-gap propositions under a uniform short-window hypothesis. -/

namespace Fleet687.PrimeWindows

/-- Specialization to the exact canonical 21/40 gap proposition. -/
theorem gap_21_40_of_epsilon (windows : EpsilonWindows) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R1.H1 :=
  natural_gap_of_epsilon (a := 21) (b := 40) (by decide) (by norm_num) windows

/-- The exact canonical 5/8 gap proposition holds with coefficient one. -/
theorem gap_5_8_of_epsilon (windows : EpsilonWindows) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1 := by
  refine ⟨1, ?_⟩
  simpa only [one_pow, one_mul] using
    (natural_gap_of_epsilon (a := 5) (b := 8) (by decide) (by norm_num) windows)

end Fleet687.PrimeWindows

#print axioms Fleet687.PrimeWindows.gap_21_40_of_epsilon
#print axioms Fleet687.PrimeWindows.gap_5_8_of_epsilon
