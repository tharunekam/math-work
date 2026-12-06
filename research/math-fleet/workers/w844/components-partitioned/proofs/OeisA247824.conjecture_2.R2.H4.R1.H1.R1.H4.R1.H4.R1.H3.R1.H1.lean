import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

-- This certificate checks the corresponding interval of @tharunekam's exact sweep.
-- Its common arithmetic and sieve lemmas credit @tushargupta-hy in the prerequisite reduction.

namespace W844MiddlePart4_1

abbrev At (A : ℕ) (v : ℤ) : Prop := W844MiddlePartitions4.H2MiddleChain.state 30110134441897 31110 2343 175 A = W844MiddlePartitions4.H2MiddleChain.state 30110134441897 31110 2343 175 0 + v

theorem initialState : At 0 0 := by simp [At]

theorem m65536 : At 65536 (-13215863660) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-13215863660) initialState (hadd := by omega)
theorem m131072 : At 131072 (-25340457513) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-12124593853) m65536 (hadd := by omega)
theorem m196608 : At 196608 (-37199076701) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-11858619188) m131072 (hadd := by omega)
theorem m262144 : At 262144 (-48825694162) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-11626617461) m196608 (hadd := by omega)
theorem m327680 : At 327680 (-59949688333) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-11123994171) m262144 (hadd := by omega)
theorem m393216 : At 393216 (-70525307795) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-10575619462) m327680 (hadd := by omega)
theorem m458752 : At 458752 (-80554955614) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-10029647819) m393216 (hadd := by omega)
theorem m524288 : At 524288 (-90071890146) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-9516934532) m458752 (hadd := by omega)
theorem m589824 : At 589824 (-99189061675) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-9117171529) m524288 (hadd := by omega)
theorem m655360 : At 655360 (-107884574137) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-8695512462) m589824 (hadd := by omega)
theorem m720896 : At 720896 (-116240294708) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-8355720571) m655360 (hadd := by omega)
theorem m786432 : At 786432 (-124283797504) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-8043502796) m720896 (hadd := by omega)
theorem m851968 : At 851968 (-132031130167) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-7747332663) m786432 (hadd := by omega)
theorem m917504 : At 917504 (-139512812431) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-7481682264) m851968 (hadd := by omega)
theorem m983040 : At 983040 (-146757194547) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-7244382116) m917504 (hadd := by omega)
theorem m1048576 : At 1048576 (-153762916618) :=
  W844MiddlePartitions4.W844Large4.midAdvance 32768 2 (-7005722071) m983040 (hadd := by omega)
theorem m1310720 : At 1310720 (-179828284319) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-26065367701) m1048576 (hadd := by omega)
theorem m1572864 : At 1572864 (-203277522768) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-23449238449) m1310720 (hadd := by omega)
theorem m1835008 : At 1835008 (-224640002143) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-21362479375) m1572864 (hadd := by omega)
theorem m2097152 : At 2097152 (-244312097047) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-19672094904) m1835008 (hadd := by omega)
theorem m2359296 : At 2359296 (-262520870493) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-18208773446) m2097152 (hadd := by omega)
theorem m2621440 : At 2621440 (-279506788805) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-16985918312) m2359296 (hadd := by omega)
theorem m2883584 : At 2883584 (-295400820062) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-15894031257) m2621440 (hadd := by omega)
theorem m3145728 : At 3145728 (-310368098080) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-14967278018) m2883584 (hadd := by omega)
theorem m3407872 : At 3407872 (-324502348697) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-14134250617) m3145728 (hadd := by omega)
theorem m3670016 : At 3670016 (-337919043599) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-13416694902) m3407872 (hadd := by omega)
theorem m3932160 : At 3932160 (-350667786449) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-12748742850) m3670016 (hadd := by omega)
theorem m4194304 : At 4194304 (-362828914918) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-12161128469) m3932160 (hadd := by omega)
theorem m4456448 : At 4456448 (-374480134205) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-11651219287) m4194304 (hadd := by omega)
theorem m4718592 : At 4718592 (-385654186178) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-11174051973) m4456448 (hadd := by omega)

end W844MiddlePart4_1

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  exact W844MiddlePart4_1.m4718592
