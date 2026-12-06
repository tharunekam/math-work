import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

-- This certificate checks the corresponding interval of @tharunekam's exact sweep.
-- Its common arithmetic and sieve lemmas credit @tushargupta-hy in the prerequisite reduction.

namespace W844MiddlePart4_3

abbrev At (A : ℕ) (v : ℤ) : Prop := W844MiddlePartitions4.H2MiddleChain.state 30110134441897 31110 2343 175 A = W844MiddlePartitions4.H2MiddleChain.state 30110134441897 31110 2343 175 26214400 + v

theorem initialState : At 26214400 0 := by simp [At]

theorem m27262976 : At 27262976 (-10560245609) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-10560245609) initialState (hadd := by omega)
theorem m28311552 : At 28311552 (-20743498191) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-10183252582) m27262976 (hadd := by omega)
theorem m29360128 : At 29360128 (-30574231278) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-9830733087) m28311552 (hadd := by omega)
theorem m30408704 : At 30408704 (-40074643083) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-9500411805) m29360128 (hadd := by omega)
theorem m31457280 : At 31457280 (-49260814552) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-9186171469) m30408704 (hadd := by omega)
theorem m32505856 : At 32505856 (-58159219639) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-8898405087) m31457280 (hadd := by omega)
theorem m33554432 : At 33554432 (-66783577521) :=
  W844MiddlePartitions4.W844Large4.midAdvance 131072 8 (-8624357882) m32505856 (hadd := by omega)
theorem m41943040 : At 41943040 (-127486393652) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-60702816131) m33554432 (hadd := by omega)
theorem m50331648 : At 50331648 (-177041185032) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-49554791380) m41943040 (hadd := by omega)
theorem m58720256 : At 58720256 (-218760319809) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-41719134777) m50331648 (hadd := by omega)
theorem m67108864 : At 67108864 (-254617182514) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-35856862705) m58720256 (hadd := by omega)
theorem m75497472 : At 75497472 (-285926112810) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-31308930296) m67108864 (hadd := by omega)
theorem m83886080 : At 83886080 (-313617652229) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-27691539419) m75497472 (hadd := by omega)
theorem m92274688 : At 92274688 (-338364388036) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-24746735807) m83886080 (hadd := by omega)
theorem m100663296 : At 100663296 (-360583471211) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-22219083175) m92274688 (hadd := by omega)
theorem m109051904 : At 109051904 (-380691924521) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-20108453310) m100663296 (hadd := by omega)
theorem m117440512 : At 117440512 (-399022300571) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-18330376050) m109051904 (hadd := by omega)
theorem m125829120 : At 125829120 (-415785361238) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-16763060667) m117440512 (hadd := by omega)
theorem m134217728 : At 134217728 (-431186064668) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-15400703430) m125829120 (hadd := by omega)
theorem m142606336 : At 142606336 (-445353543956) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-14167479288) m134217728 (hadd := by omega)
theorem m150994944 : At 150994944 (-458414652475) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-13061108519) m142606336 (hadd := by omega)
theorem m159383552 : At 159383552 (-470503620290) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-12088967815) m150994944 (hadd := by omega)
theorem m167772160 : At 167772160 (-481714170740) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-11210550450) m159383552 (hadd := by omega)
theorem m176160768 : At 176160768 (-492157554288) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-10443383548) m167772160 (hadd := by omega)
theorem m184549376 : At 184549376 (-501838696428) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-9681142140) m176160768 (hadd := by omega)
theorem m192937984 : At 192937984 (-510865693647) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-9026997219) m184549376 (hadd := by omega)
theorem m201326592 : At 201326592 (-519280439899) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-8414746252) m192937984 (hadd := by omega)
theorem m209715200 : At 209715200 (-527141461251) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-7861021352) m201326592 (hadd := by omega)
theorem m218103808 : At 218103808 (-534515391856) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-7373930605) m209715200 (hadd := by omega)
theorem m226492416 : At 226492416 (-541386292571) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-6870900715) m218103808 (hadd := by omega)

end W844MiddlePart4_3

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  exact W844MiddlePart4_3.m226492416
