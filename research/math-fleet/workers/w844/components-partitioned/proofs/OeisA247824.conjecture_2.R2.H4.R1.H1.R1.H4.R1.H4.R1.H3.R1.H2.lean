import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

-- This certificate checks the corresponding interval of @tharunekam's exact sweep.
-- Its common arithmetic and sieve lemmas credit @tushargupta-hy in the prerequisite reduction.

namespace W844MiddlePart4_2

abbrev At (A : ℕ) (v : ℤ) : Prop := W844MiddlePartitions4.H2MiddleChain.state 30110134441897 31110 2343 175 A = W844MiddlePartitions4.H2MiddleChain.state 30110134441897 31110 2343 175 4718592 + v

theorem initialState : At 4718592 0 := by simp [At]

theorem m4980736 : At 4980736 (-10731425385) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-10731425385) initialState (hadd := by omega)
theorem m5242880 : At 5242880 (-21060126582) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-10328701197) m4980736 (hadd := by omega)
theorem m5505024 : At 5505024 (-31018824781) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-9958698199) m5242880 (hadd := by omega)
theorem m5767168 : At 5767168 (-40629657456) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-9610832675) m5505024 (hadd := by omega)
theorem m6029312 : At 6029312 (-49927342250) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-9297684794) m5767168 (hadd := by omega)
theorem m6291456 : At 6291456 (-58926309234) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-8998966984) m6029312 (hadd := by omega)
theorem m6553600 : At 6553600 (-67646009571) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-8719700337) m6291456 (hadd := by omega)
theorem m6815744 : At 6815744 (-76110876403) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-8464866832) m6553600 (hadd := by omega)
theorem m7077888 : At 7077888 (-84331817207) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-8220940804) m6815744 (hadd := by omega)
theorem m7340032 : At 7340032 (-92320110203) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-7988292996) m7077888 (hadd := by omega)
theorem m7602176 : At 7602176 (-100091269026) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-7771158823) m7340032 (hadd := by omega)
theorem m7864320 : At 7864320 (-107659925553) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-7568656527) m7602176 (hadd := by omega)
theorem m8126464 : At 8126464 (-115036546559) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-7376621006) m7864320 (hadd := by omega)
theorem m8388608 : At 8388608 (-122227340294) :=
  W844MiddlePartitions4.W844Large4.midAdvance 65536 4 (-7190793735) m8126464 (hadd := by omega)
theorem m9437184 : At 9437184 (-149330150320) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-27102810026) m8388608 (hadd := by omega)
theorem m10485760 : At 10485760 (-174120715510) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-24790565190) m9437184 (hadd := by omega)
theorem m11534336 : At 11534336 (-197001758126) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-22881042616) m10485760 (hadd := by omega)
theorem m12582912 : At 12582912 (-218232309790) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-21230551664) m11534336 (hadd := by omega)
theorem m13631488 : At 13631488 (-238032831212) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-19800521422) m12582912 (hadd := by omega)
theorem m14680064 : At 14680064 (-256588785624) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-18555954412) m13631488 (hadd := by omega)
theorem m15728640 : At 15728640 (-274054785094) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-17465999470) m14680064 (hadd := by omega)
theorem m16777216 : At 16777216 (-290546948879) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-16492163785) m15728640 (hadd := by omega)
theorem m17825792 : At 17825792 (-306155844346) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-15608895467) m16777216 (hadd := by omega)
theorem m18874368 : At 18874368 (-320974728755) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-14818884409) m17825792 (hadd := by omega)
theorem m19922944 : At 19922944 (-335087245003) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-14112516248) m18874368 (hadd := by omega)
theorem m20971520 : At 20971520 (-348559974449) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-13472729446) m19922944 (hadd := by omega)
theorem m22020096 : At 22020096 (-361447069155) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-12887094706) m20971520 (hadd := by omega)
theorem m23068672 : At 23068672 (-373793259718) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-12346190563) m22020096 (hadd := by omega)
theorem m24117248 : At 24117248 (-385632098984) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-11838839266) m23068672 (hadd := by omega)
theorem m25165824 : At 25165824 (-397008799411) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-11376700427) m24117248 (hadd := by omega)
theorem m26214400 : At 26214400 (-407963511100) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-10954711689) m25165824 (hadd := by omega)

end W844MiddlePart4_2

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  exact W844MiddlePart4_2.m26214400
