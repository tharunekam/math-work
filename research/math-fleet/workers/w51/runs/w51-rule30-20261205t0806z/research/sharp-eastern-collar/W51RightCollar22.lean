import W51RightCollarBlock00
import W51RightCollarBlock01
import W51RightCollarBlock02
import W51RightCollarBlock03
import W51RightCollarBlock04
import W51RightCollarBlock05
import W51RightCollarBlock06
import W51RightCollarBlock07
import W51RightCollarBlock08
import W51RightCollarBlock09
import W51RightCollarBlock10
import W51RightCollarBlock11
import W51RightCollarBlock12
import W51RightCollarBlock13
import W51RightCollarBlock14

namespace W51.RightCollar

theorem all_states (i : Nat) (hi : i < collarTable.size) : Checked collarTable i := by
  change i < 7614 at hi
  by_cases h0 : i < 512
  · exact block00 i (by omega) h0
  by_cases h512 : i < 1024
  · exact block01 i (by omega) h512
  by_cases h1024 : i < 1536
  · exact block02 i (by omega) h1024
  by_cases h1536 : i < 2048
  · exact block03 i (by omega) h1536
  by_cases h2048 : i < 2560
  · exact block04 i (by omega) h2048
  by_cases h2560 : i < 3072
  · exact block05 i (by omega) h2560
  by_cases h3072 : i < 3584
  · exact block06 i (by omega) h3072
  by_cases h3584 : i < 4096
  · exact block07 i (by omega) h3584
  by_cases h4096 : i < 4608
  · exact block08 i (by omega) h4096
  by_cases h4608 : i < 5120
  · exact block09 i (by omega) h4608
  by_cases h5120 : i < 5632
  · exact block10 i (by omega) h5120
  by_cases h5632 : i < 6144
  · exact block11 i (by omega) h5632
  by_cases h6144 : i < 6656
  · exact block12 i (by omega) h6144
  by_cases h6656 : i < 7168
  · exact block13 i (by omega) h6656
  by_cases h7168 : i < 7614
  · exact block14 i (by omega) h7168
  omega

/-- All ten admissible patterns produce the same white-phase trace. -/
theorem white_right_mode (u : Half) (run : Driven u) (clock : Wall u) (m : Fin 10) (collar : CollarMode u m)
    (t : Nat) (white : t%2=0) : u t 1 = decide (t%4=2) :=
  white_right_of_table collarTable starts all_states u run clock m collar t white

private theorem zero_mode : ∀ j : Fin 22, lowBit 0 j.val = decide (j.val=5) := by decide +kernel

theorem white_right (u : Half) (run : Driven u) (clock : Wall u) (collar : Collar22 u)
    (t : Nat) (white : t%2=0) : u t 1 = decide (t%4=2) :=
  white_right_mode u run clock 0 (fun j => (collar j).trans (zero_mode j).symm) t white

#print axioms all_states
#print axioms white_right_mode
#print axioms white_right

end W51.RightCollar
