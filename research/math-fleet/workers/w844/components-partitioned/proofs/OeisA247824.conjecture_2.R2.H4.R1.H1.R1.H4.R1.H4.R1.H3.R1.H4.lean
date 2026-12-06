import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

-- This certificate checks the corresponding interval of @tharunekam's exact sweep.
-- Its common arithmetic and sieve lemmas credit @tushargupta-hy in the prerequisite reduction.

namespace W844MiddlePart4_4

abbrev At (A : ℕ) (v : ℤ) : Prop := W844MiddlePartitions4.H2MiddleChain.state 30110134441897 31110 2343 175 A = W844MiddlePartitions4.H2MiddleChain.state 30110134441897 31110 2343 175 226492416 + v

theorem initialState : At 226492416 0 := by simp [At]

theorem m234881024 : At 234881024 (-6409686673) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-6409686673) initialState (hadd := by omega)
theorem m243269632 : At 243269632 (-12395913256) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-5986226583) m234881024 (hadd := by omega)
theorem m251658240 : At 251658240 (-17956301897) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-5560388641) m243269632 (hadd := by omega)
theorem m260046848 : At 260046848 (-23148068023) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-5191766126) m251658240 (hadd := by omega)
theorem m268435456 : At 268435456 (-28013636455) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-4865568432) m260046848 (hadd := by omega)
theorem m276824064 : At 276824064 (-32573187851) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-4559551396) m268435456 (hadd := by omega)
theorem m285212672 : At 285212672 (-36824251144) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-4251063293) m276824064 (hadd := by omega)
theorem m293601280 : At 293601280 (-40790983762) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-3966732618) m285212672 (hadd := by omega)
theorem m301989888 : At 301989888 (-44482141412) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-3691157650) m293601280 (hadd := by omega)
theorem m310378496 : At 310378496 (-47928764026) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-3446622614) m301989888 (hadd := by omega)
theorem m318767104 : At 318767104 (-51126748035) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-3197984009) m310378496 (hadd := by omega)
theorem m327155712 : At 327155712 (-54097990568) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-2971242533) m318767104 (hadd := by omega)
theorem m335544320 : At 335544320 (-56816264269) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-2718273701) m327155712 (hadd := by omega)
theorem m343932928 : At 343932928 (-59307603257) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-2491338988) m335544320 (hadd := by omega)
theorem m352321536 : At 352321536 (-61594797297) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-2287194040) m343932928 (hadd := by omega)
theorem m360710144 : At 360710144 (-63702731550) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-2107934253) m352321536 (hadd := by omega)
theorem m369098752 : At 369098752 (-65651272490) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-1948540940) m360710144 (hadd := by omega)
theorem m377487360 : At 377487360 (-67413852592) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-1762580102) m369098752 (hadd := by omega)
theorem m385875968 : At 385875968 (-68992466015) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-1578613423) m377487360 (hadd := by omega)
theorem m394264576 : At 394264576 (-70423126615) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-1430660600) m385875968 (hadd := by omega)
theorem m402653184 : At 402653184 (-71681757575) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-1258630960) m394264576 (hadd := by omega)
theorem m411041792 : At 411041792 (-72794156605) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-1112399030) m402653184 (hadd := by omega)
theorem m419430400 : At 419430400 (-73779426683) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-985270078) m411041792 (hadd := by omega)
theorem m427819008 : At 427819008 (-74609255750) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-829829067) m419430400 (hadd := by omega)
theorem m436207616 : At 436207616 (-75306480381) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-697224631) m427819008 (hadd := by omega)
theorem m444596224 : At 444596224 (-75881502154) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-575021773) m436207616 (hadd := by omega)
theorem m452984832 : At 452984832 (-76318308792) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-436806638) m444596224 (hadd := by omega)
theorem m461373440 : At 461373440 (-76652194058) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-333885266) m452984832 (hadd := by omega)
theorem m469762048 : At 469762048 (-76884698603) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-232504545) m461373440 (hadd := by omega)
theorem m478150656 : At 478150656 (-77005180011) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 32 (-120481408) m469762048 (hadd := by omega)
theorem m483917824 : At 483917824 (-77019792477) :=
  W844MiddlePartitions4.W844Large4.midAdvance 262144 22 (-14612466) m478150656 (hadd := by omega)

end W844MiddlePart4_4

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
  exact W844MiddlePart4_4.m483917824
