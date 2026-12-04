import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Joint120CertificatesA
import FleetResearch.W23.A401119.Joint120CertificatesB
import Mathlib

/-! Joint degree-20 and degree-24 pointwise projection for A401119. Degree-24 rows were recorded by the earlier w10 computation. Numerical counts were previously tabulated by Sajid Khan Hussain and Sean A. Irvine. Each arithmetic certificate here is pure; each dependency is an ordinary Lean declaration. -/

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem joint24_three_segment_packet_3 :
    ((archived24Failures.drop 185).take 29).all archived24RowCheck = true ∧
    ((archived24Failures.drop 214).take 30).all archived24RowCheck = true ∧
    ((archived24Failures.drop 244).take 30).all archived24RowCheck = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_307 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^307+x^307=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 16)^1=V 16 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 16 16 16 256 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 16 256 256 8 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_8 := phi13_pow_step ι ζ hζ 16 8 8 64 4 4 p0_4 p0_4 (by decide +kernel)
  have p0_9 := phi13_pow_step ι ζ hζ 16 64 16 1024 8 1 p0_8 p0_1 (by decide +kernel)
  have p0_18 := phi13_pow_step ι ζ hζ 16 1024 1024 128 9 9 p0_9 p0_9 (by decide +kernel)
  have p0_19 := phi13_pow_step ι ζ hζ 16 128 16 2048 18 1 p0_18 p0_1 (by decide +kernel)
  have p0_38 := phi13_pow_step ι ζ hζ 16 2048 2048 512 19 19 p0_19 p0_19 (by decide +kernel)
  have p0_76 := phi13_pow_step ι ζ hζ 16 512 512 32 38 38 p0_38 p0_38 (by decide +kernel)
  have p0_152 := phi13_pow_step ι ζ hζ 16 32 32 1024 76 76 p0_76 p0_76 (by decide +kernel)
  have p0_153 := phi13_pow_step ι ζ hζ 16 1024 16 2 152 1 p0_152 p0_1 (by decide +kernel)
  have p0_306 := phi13_pow_step ι ζ hζ 16 2 2 4 153 153 p0_153 p0_153 (by decide +kernel)
  have p0_307 := phi13_pow_step ι ζ hζ 16 4 16 64 306 1 p0_306 p0_1 (by decide +kernel)
  have p1_1 : (V 17)^1=V 17 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 17 17 17 257 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 17 257 257 9 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_8 := phi13_pow_step ι ζ hζ 17 9 9 65 4 4 p1_4 p1_4 (by decide +kernel)
  have p1_9 := phi13_pow_step ι ζ hζ 17 65 17 1105 8 1 p1_8 p1_1 (by decide +kernel)
  have p1_18 := phi13_pow_step ι ζ hζ 17 1105 1105 3710 9 9 p1_9 p1_9 (by decide +kernel)
  have p1_19 := phi13_pow_step ι ζ hζ 17 3710 17 2457 18 1 p1_18 p1_1 (by decide +kernel)
  have p1_38 := phi13_pow_step ι ζ hζ 17 2457 2457 843 19 19 p1_19 p1_19 (by decide +kernel)
  have p1_76 := phi13_pow_step ι ζ hζ 17 843 843 3986 38 38 p1_38 p1_38 (by decide +kernel)
  have p1_152 := phi13_pow_step ι ζ hζ 17 3986 3986 942 76 76 p1_76 p1_76 (by decide +kernel)
  have p1_153 := phi13_pow_step ι ζ hζ 17 942 17 1712 152 1 p1_152 p1_1 (by decide +kernel)
  have p1_306 := phi13_pow_step ι ζ hζ 17 1712 1712 1442 153 153 p1_153 p1_153 (by decide +kernel)
  have p1_307 := phi13_pow_step ι ζ hζ 17 1442 17 127 306 1 p1_306 p1_1 (by decide +kernel)
  have p2_1 : (V 400)^1=V 400 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 400 400 400 266 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 400 266 266 76 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_8 := phi13_pow_step ι ζ hζ 400 76 76 4015 4 4 p2_4 p2_4 (by decide +kernel)
  have p2_9 := phi13_pow_step ι ζ hζ 400 4015 400 564 8 1 p2_8 p2_1 (by decide +kernel)
  have p2_18 := phi13_pow_step ι ζ hζ 400 564 564 1328 9 9 p2_9 p2_9 (by decide +kernel)
  have p2_19 := phi13_pow_step ι ζ hζ 400 1328 400 1216 18 1 p2_18 p2_1 (by decide +kernel)
  have p2_38 := phi13_pow_step ι ζ hζ 400 1216 1216 3965 19 19 p2_19 p2_19 (by decide +kernel)
  have p2_76 := phi13_pow_step ι ζ hζ 400 3965 3965 2054 38 38 p2_38 p2_38 (by decide +kernel)
  have p2_152 := phi13_pow_step ι ζ hζ 400 2054 2054 532 76 76 p2_76 p2_76 (by decide +kernel)
  have p2_153 := phi13_pow_step ι ζ hζ 400 532 400 166 152 1 p2_152 p2_1 (by decide +kernel)
  have p2_306 := phi13_pow_step ι ζ hζ 400 166 166 1046 153 153 p2_153 p2_153 (by decide +kernel)
  have p2_307 := phi13_pow_step ι ζ hζ 400 1046 400 941 306 1 p2_306 p2_1 (by decide +kernel)
  have p3_1 : (V 401)^1=V 401 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 401 401 401 267 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 401 267 267 77 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_8 := phi13_pow_step ι ζ hζ 401 77 77 4014 4 4 p3_4 p3_4 (by decide +kernel)
  have p3_9 := phi13_pow_step ι ζ hζ 401 4014 401 3082 8 1 p3_8 p3_1 (by decide +kernel)
  have p3_18 := phi13_pow_step ι ζ hζ 401 3082 3082 708 9 9 p3_9 p3_9 (by decide +kernel)
  have p3_19 := phi13_pow_step ι ζ hζ 401 708 401 2200 18 1 p3_18 p3_1 (by decide +kernel)
  have p3_38 := phi13_pow_step ι ζ hζ 401 2200 2200 834 19 19 p3_19 p3_19 (by decide +kernel)
  have p3_76 := phi13_pow_step ι ζ hζ 401 834 834 4051 38 38 p3_38 p3_38 (by decide +kernel)
  have p3_152 := phi13_pow_step ι ζ hζ 401 4051 4051 3152 76 76 p3_76 p3_76 (by decide +kernel)
  have p3_153 := phi13_pow_step ι ζ hζ 401 3152 401 3834 152 1 p3_152 p3_1 (by decide +kernel)
  have p3_306 := phi13_pow_step ι ζ hζ 401 3834 3834 2073 153 153 p3_153 p3_153 (by decide +kernel)
  have p3_307 := phi13_pow_step ι ζ hζ 401 2073 401 914 306 1 p3_306 p3_1 (by decide +kernel)
  have p4_1 : (V 3462)^1=V 3462 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3462 3462 3462 670 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 3462 670 670 374 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_8 := phi13_pow_step ι ζ hζ 3462 374 374 2787 4 4 p4_4 p4_4 (by decide +kernel)
  have p4_9 := phi13_pow_step ι ζ hζ 3462 2787 3462 1196 8 1 p4_8 p4_1 (by decide +kernel)
  have p4_18 := phi13_pow_step ι ζ hζ 3462 1196 1196 1234 9 9 p4_9 p4_9 (by decide +kernel)
  have p4_19 := phi13_pow_step ι ζ hζ 3462 1234 3462 1928 18 1 p4_18 p4_1 (by decide +kernel)
  have p4_38 := phi13_pow_step ι ζ hζ 3462 1928 1928 234 19 19 p4_19 p4_19 (by decide +kernel)
  have p4_76 := phi13_pow_step ι ζ hζ 3462 234 234 3001 38 38 p4_38 p4_38 (by decide +kernel)
  have p4_152 := phi13_pow_step ι ζ hζ 3462 3001 3001 1899 76 76 p4_76 p4_76 (by decide +kernel)
  have p4_153 := phi13_pow_step ι ζ hζ 3462 1899 3462 1812 152 1 p4_152 p4_1 (by decide +kernel)
  have p4_306 := phi13_pow_step ι ζ hζ 3462 1812 1812 440 153 153 p4_153 p4_153 (by decide +kernel)
  have p4_307 := phi13_pow_step ι ζ hζ 3462 440 3462 450 306 1 p4_306 p4_1 (by decide +kernel)
  have p5_1 : (V 3463)^1=V 3463 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3463 3463 3463 671 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 3463 671 671 375 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_8 := phi13_pow_step ι ζ hζ 3463 375 375 2786 4 4 p5_4 p5_4 (by decide +kernel)
  have p5_9 := phi13_pow_step ι ζ hζ 3463 2786 3463 968 8 1 p5_8 p5_1 (by decide +kernel)
  have p5_18 := phi13_pow_step ι ζ hζ 3463 968 968 3989 9 9 p5_9 p5_9 (by decide +kernel)
  have p5_19 := phi13_pow_step ι ζ hζ 3463 3989 3463 3903 18 1 p5_18 p5_1 (by decide +kernel)
  have p5_38 := phi13_pow_step ι ζ hζ 3463 3903 3903 2045 19 19 p5_19 p5_19 (by decide +kernel)
  have p5_76 := phi13_pow_step ι ζ hζ 3463 2045 2045 2564 38 38 p5_38 p5_38 (by decide +kernel)
  have p5_152 := phi13_pow_step ι ζ hζ 3463 2564 2564 560 76 76 p5_76 p5_76 (by decide +kernel)
  have p5_153 := phi13_pow_step ι ζ hζ 3463 560 3463 1603 152 1 p5_152 p5_1 (by decide +kernel)
  have p5_306 := phi13_pow_step ι ζ hζ 3463 1603 1603 3930 153 153 p5_153 p5_153 (by decide +kernel)
  have p5_307 := phi13_pow_step ι ζ hζ 3463 3930 3463 509 306 1 p5_306 p5_1 (by decide +kernel)
  have a0 : V 16+1=V 17 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 16 1 17 (by decide +kernel)
  have d0 : (V 16+1)^307+(V 16)^307=V 63 := by
    rw [a0]
    change (phi13WordVal ι ζ 17)^307+(phi13WordVal ι ζ 16)^307=phi13WordVal ι ζ 63
    rw [p1_307,p0_307]
    exact phi13_add_words ι ζ 127 64 63 (by decide +kernel)
  have d1 : (V 17+1)^307+(V 17)^307=V 63 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 400+1=V 401 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 400 1 401 (by decide +kernel)
  have d2 : (V 400+1)^307+(V 400)^307=V 63 := by
    rw [a2]
    change (phi13WordVal ι ζ 401)^307+(phi13WordVal ι ζ 400)^307=phi13WordVal ι ζ 63
    rw [p3_307,p2_307]
    exact phi13_add_words ι ζ 914 941 63 (by decide +kernel)
  have d3 : (V 401+1)^307+(V 401)^307=V 63 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3462+1=V 3463 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3462 1 3463 (by decide +kernel)
  have d4 : (V 3462+1)^307+(V 3462)^307=V 63 := by
    rw [a4]
    change (phi13WordVal ι ζ 3463)^307+(phi13WordVal ι ζ 3462)^307=phi13WordVal ι ζ 63
    rw [p5_307,p4_307]
    exact phi13_add_words ι ζ 509 450 63 (by decide +kernel)
  have d5 : (V 3463+1)^307+(V 3463)^307=V 63 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 16,V 17,V 400,V 401,V 3462,V 3463]
  have hmem (i : Fin 6) : (f i+1)^307+(f i)^307=V 63 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 17 16 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 400 16 384 2709 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 400 17 385 3363 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 401 16 385 3363 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 401 17 384 2709 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 401 400 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3462 16 3478 3446 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3462 17 3479 860 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3462 400 3094 3384 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3462 401 3095 3487 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3463 16 3479 860 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3463 17 3478 3446 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3463 400 3095 3487 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3463 401 3094 3384 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3463 3462 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 63,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_479 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^479+x^479=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 130)^1=V 130 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 130 130 130 6 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 130 6 130 780 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 130 780 780 120 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 130 120 130 782 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 130 782 782 124 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 130 124 124 2735 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_29 := phi13_pow_step ι ζ hζ 130 2735 130 756 28 1 p0_28 p0_1 (by decide +kernel)
  have p0_58 := phi13_pow_step ι ζ hζ 130 756 756 2765 29 29 p0_29 p0_29 (by decide +kernel)
  have p0_59 := phi13_pow_step ι ζ hζ 130 2765 130 3278 58 1 p0_58 p0_1 (by decide +kernel)
  have p0_118 := phi13_pow_step ι ζ hζ 130 3278 3278 3369 59 59 p0_59 p0_59 (by decide +kernel)
  have p0_119 := phi13_pow_step ι ζ hζ 130 3369 130 3814 118 1 p0_118 p0_1 (by decide +kernel)
  have p0_238 := phi13_pow_step ι ζ hζ 130 3814 3814 2377 119 119 p0_119 p0_119 (by decide +kernel)
  have p0_239 := phi13_pow_step ι ζ hζ 130 2377 130 2504 238 1 p0_238 p0_1 (by decide +kernel)
  have p0_478 := phi13_pow_step ι ζ hζ 130 2504 2504 3509 239 239 p0_239 p0_239 (by decide +kernel)
  have p0_479 := phi13_pow_step ι ζ hζ 130 3509 130 476 478 1 p0_478 p0_1 (by decide +kernel)
  have p1_1 : (V 131)^1=V 131 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 131 131 131 7 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 131 7 131 905 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 131 905 905 107 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 131 107 131 2755 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 131 2755 2755 3544 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 131 3544 3544 3125 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_29 := phi13_pow_step ι ζ hζ 131 3125 131 3823 28 1 p1_28 p1_1 (by decide +kernel)
  have p1_58 := phi13_pow_step ι ζ hζ 131 3823 3823 2312 29 29 p1_29 p1_29 (by decide +kernel)
  have p1_59 := phi13_pow_step ι ζ hζ 131 2312 131 195 58 1 p1_58 p1_1 (by decide +kernel)
  have p1_118 := phi13_pow_step ι ζ hζ 131 195 195 4088 59 59 p1_59 p1_59 (by decide +kernel)
  have p1_119 := phi13_pow_step ι ζ hζ 131 4088 131 3127 118 1 p1_118 p1_1 (by decide +kernel)
  have p1_238 := phi13_pow_step ι ζ hζ 131 3127 3127 1941 119 119 p1_119 p1_119 (by decide +kernel)
  have p1_239 := phi13_pow_step ι ζ hζ 131 1941 131 545 238 1 p1_238 p1_1 (by decide +kernel)
  have p1_478 := phi13_pow_step ι ζ hζ 131 545 545 1057 239 239 p1_239 p1_239 (by decide +kernel)
  have p1_479 := phi13_pow_step ι ζ hζ 131 1057 131 780 478 1 p1_478 p1_1 (by decide +kernel)
  have p2_1 : (V 272)^1=V 272 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 272 272 272 264 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 272 264 272 1911 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 272 1911 1911 2626 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 272 2626 272 1655 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 272 1655 1655 2634 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 272 2634 2634 3483 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_29 := phi13_pow_step ι ζ hζ 272 3483 272 730 28 1 p2_28 p2_1 (by decide +kernel)
  have p2_58 := phi13_pow_step ι ζ hζ 272 730 730 3737 29 29 p2_29 p2_29 (by decide +kernel)
  have p2_59 := phi13_pow_step ι ζ hζ 272 3737 272 3868 58 1 p2_58 p2_1 (by decide +kernel)
  have p2_118 := phi13_pow_step ι ζ hζ 272 3868 3868 1016 59 59 p2_59 p2_59 (by decide +kernel)
  have p2_119 := phi13_pow_step ι ζ hζ 272 1016 272 1950 118 1 p2_118 p2_1 (by decide +kernel)
  have p2_238 := phi13_pow_step ι ζ hζ 272 1950 1950 510 119 119 p2_119 p2_119 (by decide +kernel)
  have p2_239 := phi13_pow_step ι ζ hζ 272 510 272 495 238 1 p2_238 p2_1 (by decide +kernel)
  have p2_478 := phi13_pow_step ι ζ hζ 272 495 495 2976 239 239 p2_239 p2_239 (by decide +kernel)
  have p2_479 := phi13_pow_step ι ζ hζ 272 2976 272 1447 478 1 p2_478 p2_1 (by decide +kernel)
  have p3_1 : (V 273)^1=V 273 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 273 273 273 265 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 273 265 273 1902 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 273 1902 1902 2819 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 273 2819 273 1937 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 273 1937 1937 427 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 273 427 427 1103 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_29 := phi13_pow_step ι ζ hζ 273 1103 273 3999 28 1 p3_28 p3_1 (by decide +kernel)
  have p3_58 := phi13_pow_step ι ζ hζ 273 3999 3999 1023 29 29 p3_29 p3_29 (by decide +kernel)
  have p3_59 := phi13_pow_step ι ζ hζ 273 1023 273 785 58 1 p3_58 p3_1 (by decide +kernel)
  have p3_118 := phi13_pow_step ι ζ hζ 273 785 785 297 59 59 p3_59 p3_59 (by decide +kernel)
  have p3_119 := phi13_pow_step ι ζ hζ 273 297 273 1359 118 1 p3_118 p3_1 (by decide +kernel)
  have p3_238 := phi13_pow_step ι ζ hζ 273 1359 1359 3874 119 119 p3_119 p3_119 (by decide +kernel)
  have p3_239 := phi13_pow_step ι ζ hζ 273 3874 273 131 238 1 p3_238 p3_1 (by decide +kernel)
  have p3_478 := phi13_pow_step ι ζ hζ 273 131 131 7 239 239 p3_239 p3_239 (by decide +kernel)
  have p3_479 := phi13_pow_step ι ζ hζ 273 7 273 1911 478 1 p3_478 p3_1 (by decide +kernel)
  have p4_1 : (V 544)^1=V 544 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 544 544 544 1056 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 544 1056 544 1094 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 544 1094 1094 3947 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 544 3947 544 1126 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 544 1126 1126 2923 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 544 2923 2923 2450 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_29 := phi13_pow_step ι ζ hζ 544 2450 544 2351 28 1 p4_28 p4_1 (by decide +kernel)
  have p4_58 := phi13_pow_step ι ζ hζ 544 2351 2351 1629 29 29 p4_29 p4_29 (by decide +kernel)
  have p4_59 := phi13_pow_step ι ζ hζ 544 1629 544 3644 58 1 p4_58 p4_1 (by decide +kernel)
  have p4_118 := phi13_pow_step ι ζ hζ 544 3644 3644 2032 59 59 p4_59 p4_59 (by decide +kernel)
  have p4_119 := phi13_pow_step ι ζ hζ 544 2032 544 391 118 1 p4_118 p4_1 (by decide +kernel)
  have p4_238 := phi13_pow_step ι ζ hζ 544 391 391 31 119 119 p4_119 p4_119 (by decide +kernel)
  have p4_239 := phi13_pow_step ι ζ hζ 544 31 544 542 238 1 p4_238 p4_1 (by decide +kernel)
  have p4_478 := phi13_pow_step ι ζ hζ 544 542 542 372 239 239 p4_239 p4_239 (by decide +kernel)
  have p4_479 := phi13_pow_step ι ζ hζ 544 372 544 1686 478 1 p4_478 p4_1 (by decide +kernel)
  have p5_1 : (V 545)^1=V 545 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 545 545 545 1057 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 545 1057 545 583 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 545 583 583 4042 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 545 4042 545 633 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 545 633 633 2718 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 545 2718 2718 886 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_29 := phi13_pow_step ι ζ hζ 545 886 545 386 28 1 p5_28 p5_1 (by decide +kernel)
  have p5_58 := phi13_pow_step ι ζ hζ 545 386 386 14 29 29 p5_29 p5_29 (by decide +kernel)
  have p5_59 := phi13_pow_step ι ζ hζ 545 14 545 561 58 1 p5_58 p5_1 (by decide +kernel)
  have p5_118 := phi13_pow_step ι ζ hζ 545 561 561 1313 59 59 p5_59 p5_59 (by decide +kernel)
  have p5_119 := phi13_pow_step ι ζ hζ 545 1313 545 854 118 1 p5_118 p5_1 (by decide +kernel)
  have p5_238 := phi13_pow_step ι ζ hζ 545 854 854 3779 119 119 p5_119 p5_119 (by decide +kernel)
  have p5_239 := phi13_pow_step ι ζ hζ 545 3779 545 4030 238 1 p5_238 p5_1 (by decide +kernel)
  have p5_478 := phi13_pow_step ι ζ hζ 545 4030 4030 2046 239 239 p5_239 p5_239 (by decide +kernel)
  have p5_479 := phi13_pow_step ι ζ hζ 545 2046 545 1094 478 1 p5_478 p5_1 (by decide +kernel)
  have a0 : V 130+1=V 131 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 130 1 131 (by decide +kernel)
  have d0 : (V 130+1)^479+(V 130)^479=V 720 := by
    rw [a0]
    change (phi13WordVal ι ζ 131)^479+(phi13WordVal ι ζ 130)^479=phi13WordVal ι ζ 720
    rw [p1_479,p0_479]
    exact phi13_add_words ι ζ 780 476 720 (by decide +kernel)
  have d1 : (V 131+1)^479+(V 131)^479=V 720 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 272+1=V 273 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 272 1 273 (by decide +kernel)
  have d2 : (V 272+1)^479+(V 272)^479=V 720 := by
    rw [a2]
    change (phi13WordVal ι ζ 273)^479+(phi13WordVal ι ζ 272)^479=phi13WordVal ι ζ 720
    rw [p3_479,p2_479]
    exact phi13_add_words ι ζ 1911 1447 720 (by decide +kernel)
  have d3 : (V 273+1)^479+(V 273)^479=V 720 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 544+1=V 545 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 544 1 545 (by decide +kernel)
  have d4 : (V 544+1)^479+(V 544)^479=V 720 := by
    rw [a4]
    change (phi13WordVal ι ζ 545)^479+(phi13WordVal ι ζ 544)^479=phi13WordVal ι ζ 720
    rw [p5_479,p4_479]
    exact phi13_add_words ι ζ 1094 1686 720 (by decide +kernel)
  have d5 : (V 545+1)^479+(V 545)^479=V 720 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 130,V 131,V 272,V 273,V 544,V 545]
  have hmem (i : Fin 6) : (f i+1)^479+(f i)^479=V 720 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 131 130 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 272 130 402 1522 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 272 131 403 1837 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 273 130 403 1837 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 273 131 402 1522 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 273 272 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 544 130 674 1357 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 544 131 675 952 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 544 272 816 1849 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 544 273 817 3900 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 545 130 675 952 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 545 131 674 1357 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 545 272 817 3900 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 545 273 816 1849 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 545 544 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 720,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_251 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^251+x^251)^16 = (x+1)^251+x^251 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_3 : (V 686) ^ 3 = V 791 := descent_word_chain ι hζ 791 p686_2 p686_1 (by decide +kernel)
  have p686_6 : (V 686) ^ 6 = V 317 := descent_word_chain ι hζ 317 p686_3 p686_3 (by decide +kernel)
  have p686_7 : (V 686) ^ 7 = V 3152 := descent_word_chain ι hζ 3152 p686_6 p686_1 (by decide +kernel)
  have p686_14 : (V 686) ^ 14 = V 3199 := descent_word_chain ι hζ 3199 p686_7 p686_7 (by decide +kernel)
  have p686_15 : (V 686) ^ 15 = V 1122 := descent_word_chain ι hζ 1122 p686_14 p686_1 (by decide +kernel)
  have p686_30 : (V 686) ^ 30 = V 2939 := descent_word_chain ι hζ 2939 p686_15 p686_15 (by decide +kernel)
  have p686_31 : (V 686) ^ 31 = V 1200 := descent_word_chain ι hζ 1200 p686_30 p686_1 (by decide +kernel)
  have p686_62 : (V 686) ^ 62 = V 1410 := descent_word_chain ι hζ 1410 p686_31 p686_31 (by decide +kernel)
  have p686_124 : (V 686) ^ 124 = V 142 := descent_word_chain ι hζ 142 p686_62 p686_62 (by decide +kernel)
  have p686_125 : (V 686) ^ 125 = V 3486 := descent_word_chain ι hζ 3486 p686_124 p686_1 (by decide +kernel)
  have p686_250 : (V 686) ^ 250 = V 990 := descent_word_chain ι hζ 990 p686_125 p686_125 (by decide +kernel)
  have p686_251 : (V 686) ^ 251 = V 314 := descent_word_chain ι hζ 314 p686_250 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_3 : (V 687) ^ 3 = V 1486 := descent_word_chain ι hζ 1486 p687_2 p687_1 (by decide +kernel)
  have p687_6 : (V 687) ^ 6 = V 3873 := descent_word_chain ι hζ 3873 p687_3 p687_3 (by decide +kernel)
  have p687_7 : (V 687) ^ 7 = V 652 := descent_word_chain ι hζ 652 p687_6 p687_1 (by decide +kernel)
  have p687_14 : (V 687) ^ 14 = V 114 := descent_word_chain ι hζ 114 p687_7 p687_7 (by decide +kernel)
  have p687_15 : (V 687) ^ 15 = V 3703 := descent_word_chain ι hζ 3703 p687_14 p687_1 (by decide +kernel)
  have p687_30 : (V 687) ^ 30 = V 2122 := descent_word_chain ι hζ 2122 p687_15 p687_15 (by decide +kernel)
  have p687_31 : (V 687) ^ 31 = V 840 := descent_word_chain ι hζ 840 p687_30 p687_1 (by decide +kernel)
  have p687_62 : (V 687) ^ 62 = V 3991 := descent_word_chain ι hζ 3991 p687_31 p687_31 (by decide +kernel)
  have p687_124 : (V 687) ^ 124 = V 959 := descent_word_chain ι hζ 959 p687_62 p687_62 (by decide +kernel)
  have p687_125 : (V 687) ^ 125 = V 403 := descent_word_chain ι hζ 403 p687_124 p687_1 (by decide +kernel)
  have p687_250 : (V 687) ^ 250 = V 271 := descent_word_chain ι hζ 271 p687_125 p687_125 (by decide +kernel)
  have p687_251 : (V 687) ^ 251 = V 2271 := descent_word_chain ι hζ 2271 p687_250 p687_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have p2533_1 : (V 2533) ^ 1 = V 2533 := pow_one _
  have p2533_2 : (V 2533) ^ 2 = V 2532 := descent_word_chain ι hζ 2532 p2533_1 p2533_1 (by decide +kernel)
  have p2533_4 : (V 2533) ^ 4 = V 2533 := descent_word_chain ι hζ 2533 p2533_2 p2533_2 (by decide +kernel)
  have p2533_8 : (V 2533) ^ 8 = V 2532 := descent_word_chain ι hζ 2532 p2533_4 p2533_4 (by decide +kernel)
  have p2533_16 : (V 2533) ^ 16 = V 2533 := descent_word_chain ι hζ 2533 p2533_8 p2533_8 (by decide +kernel)
  have hD : (V 686+1)^251 + (V 686)^251 = V 2533 := by
    rw [hp,p687_251,p686_251]
    exact phi13_add_words ι ζ 2271 314 2533 (by decide +kernel)
  refine ⟨V 686,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 846 686 480 (by decide +kernel)
    change V 846 + V 686 = V 480 at hz
    rw [← p686_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 480 529 1 (by decide +kernel)
    change V 480 * V 529 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2533_16

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_283 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^283+x^283)^16 = (x+1)^283+x^283 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 190+1 = V 191 := by
    rw [← hone]
    exact phi13_add_words ι ζ 190 1 191 (by decide +kernel)
  have p190_1 : (V 190) ^ 1 = V 190 := pow_one _
  have p190_2 : (V 190) ^ 2 = V 1366 := descent_word_chain ι hζ 1366 p190_1 p190_1 (by decide +kernel)
  have p190_4 : (V 190) ^ 4 = V 3683 := descent_word_chain ι hζ 3683 p190_2 p190_2 (by decide +kernel)
  have p190_8 : (V 190) ^ 8 = V 2394 := descent_word_chain ι hζ 2394 p190_4 p190_4 (by decide +kernel)
  have p190_16 : (V 190) ^ 16 = V 3251 := descent_word_chain ι hζ 3251 p190_8 p190_8 (by decide +kernel)
  have p190_17 : (V 190) ^ 17 = V 2776 := descent_word_chain ι hζ 2776 p190_16 p190_1 (by decide +kernel)
  have p190_34 : (V 190) ^ 34 = V 3229 := descent_word_chain ι hζ 3229 p190_17 p190_17 (by decide +kernel)
  have p190_35 : (V 190) ^ 35 = V 1171 := descent_word_chain ι hζ 1171 p190_34 p190_1 (by decide +kernel)
  have p190_70 : (V 190) ^ 70 = V 391 := descent_word_chain ι hζ 391 p190_35 p190_35 (by decide +kernel)
  have p190_140 : (V 190) ^ 140 = V 31 := descent_word_chain ι hζ 31 p190_70 p190_70 (by decide +kernel)
  have p190_141 : (V 190) ^ 141 = V 3370 := descent_word_chain ι hζ 3370 p190_140 p190_1 (by decide +kernel)
  have p190_282 : (V 190) ^ 282 = V 1740 := descent_word_chain ι hζ 1740 p190_141 p190_141 (by decide +kernel)
  have p190_283 : (V 190) ^ 283 = V 3176 := descent_word_chain ι hζ 3176 p190_282 p190_1 (by decide +kernel)
  have p191_1 : (V 191) ^ 1 = V 191 := pow_one _
  have p191_2 : (V 191) ^ 2 = V 1367 := descent_word_chain ι hζ 1367 p191_1 p191_1 (by decide +kernel)
  have p191_4 : (V 191) ^ 4 = V 3682 := descent_word_chain ι hζ 3682 p191_2 p191_2 (by decide +kernel)
  have p191_8 : (V 191) ^ 8 = V 2395 := descent_word_chain ι hζ 2395 p191_4 p191_4 (by decide +kernel)
  have p191_16 : (V 191) ^ 16 = V 3250 := descent_word_chain ι hζ 3250 p191_8 p191_8 (by decide +kernel)
  have p191_17 : (V 191) ^ 17 = V 1748 := descent_word_chain ι hζ 1748 p191_16 p191_1 (by decide +kernel)
  have p191_34 : (V 191) ^ 34 = V 3661 := descent_word_chain ι hζ 3661 p191_17 p191_17 (by decide +kernel)
  have p191_35 : (V 191) ^ 35 = V 3510 := descent_word_chain ι hζ 3510 p191_34 p191_1 (by decide +kernel)
  have p191_70 : (V 191) ^ 70 = V 1950 := descent_word_chain ι hζ 1950 p191_35 p191_35 (by decide +kernel)
  have p191_140 : (V 191) ^ 140 = V 510 := descent_word_chain ι hζ 510 p191_70 p191_70 (by decide +kernel)
  have p191_141 : (V 191) ^ 141 = V 2771 := descent_word_chain ι hζ 2771 p191_140 p191_1 (by decide +kernel)
  have p191_282 : (V 191) ^ 282 = V 3288 := descent_word_chain ι hζ 3288 p191_141 p191_141 (by decide +kernel)
  have p191_283 : (V 191) ^ 283 = V 1420 := descent_word_chain ι hζ 1420 p191_282 p191_1 (by decide +kernel)
  have p2532_1 : (V 2532) ^ 1 = V 2532 := pow_one _
  have p2532_2 : (V 2532) ^ 2 = V 2533 := descent_word_chain ι hζ 2533 p2532_1 p2532_1 (by decide +kernel)
  have p2532_4 : (V 2532) ^ 4 = V 2532 := descent_word_chain ι hζ 2532 p2532_2 p2532_2 (by decide +kernel)
  have p2532_8 : (V 2532) ^ 8 = V 2533 := descent_word_chain ι hζ 2533 p2532_4 p2532_4 (by decide +kernel)
  have p2532_16 : (V 2532) ^ 16 = V 2532 := descent_word_chain ι hζ 2532 p2532_8 p2532_8 (by decide +kernel)
  have hD : (V 190+1)^283 + (V 190)^283 = V 2532 := by
    rw [hp,p191_283,p190_283]
    exact phi13_add_words ι ζ 1420 3176 2532 (by decide +kernel)
  refine ⟨V 190,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 3251 190 3085 (by decide +kernel)
    change V 3251 + V 190 = V 3085 at hz
    rw [← p190_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 3085 720 1 (by decide +kernel)
    change V 3085 * V 720 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p2532_16

end

section

open OMA.S_oeis_a401119

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

end

section

open OMA.S_oeis_a401119

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

end

section

open OMA.S_oeis_a401119

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

end

section

open OMA.S_oeis_a401119

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

end

section

open OMA.S_oeis_a401119

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

end

section

open OMA.S_oeis_a401119

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem diffUnif_le_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d ≤ OMA.S_oeis_a401119.diffUnif n e := by
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 n) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    by_cases hb : b = 0
    · subst b
      change (differenceFiber d a 0).ncard ≤ _
      rw [differenceFiber_zero_eq_empty_of_injective d
        (power_injective_of_inverse d e hinv) a ha, Set.ncard_empty]
      exact Nat.zero_le _
    · calc
        (differenceFiber d a b).ncard = (differenceFiber e b a).ncard :=
          Set.ncard_congr' (inversePowerFiberEquiv d e hinv hrev a b)
        _ ≤ OMA.S_oeis_a401119.diffUnif n e :=
          ncard_differenceFiber_le_diffUnif n e b a hb

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem diffUnif_eq_of_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e := by
  apply diffUnif_eq_of_power_inverse n d e
  · exact power_comp_mod_inverse n d e hn hd he hde
  · apply power_comp_mod_inverse n e d hn he hd
    simpa only [Nat.mul_comm e d] using hde

end

section

open OMA.S_oeis_a401119

theorem diffUnif_eq_of_frobenius_or_inverse_residue {t d r j : ℕ} (ht : 2 ≤ t)
    (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < t)
    (h : d = (2 ^ j * r) % (2 ^ t - 1) ∨
      (d * r) % (2 ^ t - 1) = 2 ^ j) : diffUnif t d = diffUnif t r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod t r j (by omega) hr hd
  · have hfour : 4 ≤ 2 ^ t := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have hone : 2 ^ t % (2 ^ t - 1) = 1 := by
      have hp : Nat.ModEq (2 ^ t - 1) (2 ^ t) 1 := Nat.modEq_sub (by omega)
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ t - 1)] using hp
    have hm : (d * (2 ^ (t - j) * r)) % (2 ^ t - 1) = 1 := by
      calc
        _ = ((d * r) * 2 ^ (t - j)) % (2 ^ t - 1) := by ac_rfl
        _ = (((d * r) % (2 ^ t - 1)) * 2 ^ (t - j)) % (2 ^ t - 1) :=
          (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ← pow_add, show j + (t - j) = t by omega, hone]
    exact (diffUnif_eq_of_mod_inverse t d (2 ^ (t - j) * r) (by omega) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hm).trans
        (diffUnif_frobenius t r (t - j))

end

section

open OMA.S_oeis_a401119

theorem twenty_pointwise_from_verified_classes {d : ℕ}
    (hd : d∈(Finset.Icc 1 (2^20-2)).filter (fun j => Nat.gcd j (2^20-1)=1 ∧ diffUnif 20 j=4))
    (h10 : tenGoodBit (d%1023)=true) (h4 : d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14)
    (hneg : ∀ i<1299, diffUnif 20 (twentyRefExponent i)≠4) :
    orbit 20 d∈twentySurvivingOrbits := by
  have ⟨hr,hc,hδ⟩ := Finset.mem_filter.mp hd
  obtain ⟨e,he,alt⟩ := twenty_normalized_lift_coverage h10 h4 hc
  rcases alt with hp | ⟨i,hi,k,hk,he0,hr0,hs⟩
  · have horb := (orbit_eq_of_mem (by decide : 0<20) he).symm
    change e=983039 ∨ e=1057 ∨ e=370027 at hp
    rcases hp with rfl|rfl|rfl
    · simp only [twentySurvivingOrbits,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl horb
    · simp only [twentySurvivingOrbits,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inr (Or.inl horb)
    · simp only [twentySurvivingOrbits,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inr (Or.inr horb)
  · have htransport := diffUnif_eq_of_frobenius_or_inverse_residue (t:=20)
      (by decide) he0 hr0 hk hs
    obtain ⟨s,_,hey⟩ := Finset.mem_image.mp he
    have hd0 : d≠0 := by have hp := (Finset.mem_Icc.mp hr).1; omega
    have hsame : diffUnif 20 e=diffUnif 20 d := by
      rw [← hey] at he0 ⊢
      exact diffUnif_shift_mod 20 d s (by decide) hd0 he0
    exact False.elim (hneg i hi (htransport.symm.trans (hsame.trans hδ)))

end

section

open OMA.S_oeis_a401119

def twentyLogIndexCheck (i : ℕ) : Bool :=
  match twentyLogGroups[i/112]? with
  | none => false
  | some g =>
    match g[i%112]? with
    | none => false
    | some row => row.1 == twentyRefExponent i

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem twenty_log_indices_certified :
    (List.range 1288).all twentyLogIndexCheck=true := by decide +kernel

end

section

open OMA.S_oeis_a401119

theorem twenty_log_group_verified {g : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))}
    (hg : g∈twentyLogGroups) : g.all twentyLogRowCheck = true := by
  have h : g∈twentyLogGroups.take 6 ++ twentyLogGroups.drop 6 := by
    rwa [List.take_append_drop]
  rcases List.mem_append.mp h with h | h
  · exact List.all_eq_true.mp joint20_first_six_groups g h
  · exact List.all_eq_true.mp joint20_last_six_groups g h

end

section

open OMA.S_oeis_a401119

theorem twenty_logged_negative_bound {d b : ℕ} {ps : List (ℕ × ℕ × ℕ)}
    {g : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))}
    (hg : g∈twentyLogGroups) (hp : (d,b,ps)∈g) : 6≤diffUnif 20 d :=
  twenty_log_collision_six (List.all_eq_true.mp (twenty_log_group_verified hg) (d,b,ps) hp)

end

section

open OMA.S_oeis_a401119

theorem twenty_first_1288_excluded {i : ℕ} (hi : i<1288) : diffUnif 20 (twentyRefExponent i)≠4 := by
  have h := List.all_eq_true.mp twenty_log_indices_certified i (List.mem_range.mpr hi)
  unfold twentyLogIndexCheck at h
  cases hg : twentyLogGroups[i/112]? with
  | none => simp [hg] at h
  | some g =>
    cases hp : g[i%112]? with
    | none => simp [hg,hp] at h
    | some p =>
      obtain ⟨d,b,ps⟩ := p
      simp only [hg,hp,beq_iff_eq] at h
      have hv := twenty_logged_negative_bound (List.mem_of_getElem? hg) (List.mem_of_getElem? hp)
      change 6≤diffUnif 20 d at hv
      change d=twentyRefExponent i at h
      intro hδ
      have hδd : diffUnif 20 d=4 := (congrArg (diffUnif 20) h).trans hδ
      omega

end

section

open OMA.S_oeis_a401119

def twentyAgreementShift : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 11
  | 3 => 2
  | 4 => 15
  | 5 => 2
  | 6 => 12
  | 7 => 15
  | 8 => 19
  | _ => 7

end

section

open OMA.S_oeis_a401119

theorem twenty_agreement_numeric_inputs : ∀ i : Fin 10,
    let d := twentyRefExponent (1288+i.val)
    let k := twentyAgreementShift i.val
    let g := Nat.gcd (max d (2^k) - min d (2^k)) (2^20-1)
    d≠0 ∧ (2^20-1)*4 < (g+1)*g := by decide +kernel

end

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem power_agreement_finset {K : Type*} [Field K] [Finite K]
    {g d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hg : g ∣ Nat.card K - 1) (hde : Nat.ModEq g d e) :
    ∃ s : Finset K, s.card = g + 1 ∧ ∀ x ∈ s, x ^ d = x ^ e := by
  classical
  obtain ⟨v, hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hgo : g ∣ orderOf v := by rwa [hv, Nat.card_units]
  have hnz : orderOf v ≠ 0 := by rw [hv]; exact Nat.card_pos.ne'
  let H := Subgroup.zpowers (v ^ (orderOf v / g))
  have hcardH : Nat.card H = g := by
    change Nat.card (Subgroup.zpowers (v ^ (orderOf v / g))) = g
    rw [Nat.card_zpowers, orderOf_pow_orderOf_div hnz hgo]
  let : Fintype H := Fintype.ofFinite H
  let f : H → K := fun u => ((u : Kˣ) : K)
  have hf : Function.Injective f := fun u v h => Subtype.ext (Units.ext h)
  have hzero : (0 : K) ∉ Finset.univ.image f := by
    intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
    exact (u : Kˣ).ne_zero hu
  refine ⟨insert 0 (Finset.univ.image f), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzero, Finset.card_image_of_injective _ hf,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcardH]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [zero_pow hd, zero_pow he]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      have hup : u ^ g = 1 := by rw [← hcardH]; exact pow_card_eq_one'
      have hu := pow_eq_pow_of_modEq hde hup
      have hu' := congrArg (fun y : H => ((y : Kˣ) : K)) hu
      simpa only [f, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using hu'

end

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem additive_agreement_pair_bound {K : Type*} [Field K] [CharP K 2]
    [Fintype K] [DecidableEq K] (f : K → K) (L : K →+ K) (s : Finset K) (D : ℕ)
    (hag : ∀ x ∈ s, f x = L x)
    (hD : ∀ a : K, a ≠ 0 →
      (Finset.univ.filter (fun x : K => f (x + a) + f x = L a)).card ≤ D) :
    s.card * (s.card - 1) ≤ (Fintype.card K - 1) * D := by
  let inc : K × K → K := fun p => p.1 + p.2
  let T : Finset K := Finset.univ.erase 0
  have hmaps : Set.MapsTo inc (s.offDiag : Set (K × K)) (T : Set K) := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hz
    change p.1 + p.2 = 0 at hz
    exact (Finset.mem_offDiag.mp hp).2.2 (CharTwo.add_eq_zero.mp hz)
  have hcount (a : K) :
      (s.offDiag.filter (fun p => inc p = a)).card ≤
        (Finset.univ.filter (fun x : K => f (x + a) + f x = L a)).card := by
    apply Finset.card_le_card_of_injOn (fun p : K × K => p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hp
      change x + y = a at he
      subst a
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change f (x + (x + y)) + f x = L (x + y)
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, hag y hy, hag x hx, map_add]
      exact add_comm _ _
    · rintro ⟨x,y⟩ hp ⟨w,z⟩ hq hfirst
      change x = w at hfirst
      subst w
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      change x + y = a at h1
      change x + z = a at h2
      exact Prod.ext rfl (add_left_cancel (h1.trans h2.symm))
  calc
    s.card * (s.card - 1) = s.offDiag.card := by
      rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
    _ = ∑ a ∈ T, (s.offDiag.filter (fun p => inc p = a)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _a ∈ T, D := Finset.sum_le_sum fun a ha =>
      (hcount a).trans (hD a (Finset.mem_erase.mp ha).1)
    _ = (Fintype.card K - 1) * D := by
      simp [T]

end

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem power_additive_agreement_sieve {n d : ℕ} (hn : 0 < n)
    (L : GaloisField 2 n →+ GaloisField 2 n) (s : Finset (GaloisField 2 n))
    (hag : ∀ x ∈ s, x ^ d = L x) :
    s.card * (s.card - 1) ≤ (2 ^ n - 1) * diffUnif n d := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hD (a : GaloisField 2 n) (ha : a ≠ 0) :
      (Finset.univ.filter (fun x : GaloisField 2 n => (x + a)^d + x^d = L a)).card ≤
        diffUnif n d := by
    let t := Finset.univ.filter (fun x : GaloisField 2 n => (x + a)^d + x^d = L a)
    have heq : (t : Set (GaloisField 2 n)) = differenceFiber d a (L a) := by
      ext x
      simp [t, differenceFiber]
    calc
      t.card = (t : Set (GaloisField 2 n)).ncard := (Set.ncard_coe_finset t).symm
      _ = (differenceFiber d a (L a)).ncard := congrArg Set.ncard heq
      _ ≤ diffUnif n d := ncard_differenceFiber_le_diffUnif n d a (L a) ha
  have hh := additive_agreement_pair_bound (fun x : GaloisField 2 n => x^d) L s
    (diffUnif n d) hag hD
  simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne'] using hh

end

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem frobenius_agreement_divisor_sieve {n d g : ℕ} (hn : 0 < n) (hd : d ≠ 0)
    (i : ℕ) (hg : g ∣ 2 ^ n - 1) (hde : Nat.ModEq g d (2 ^ i)) :
    (g + 1) * g ≤ (2 ^ n - 1) * diffUnif n d := by
  have hcard : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n hn.ne'
  obtain ⟨s, hs, hag⟩ := power_agreement_finset (K := GaloisField 2 n) hd
    (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0)) (hcard.symm ▸ hg) hde
  let L := (iterateFrobenius (GaloisField 2 n) 2 i).toAddMonoidHom
  have hl (x : GaloisField 2 n) : L x = x^(2^i) := iterateFrobenius_def ..
  have hh := power_additive_agreement_sieve hn L s (fun x hx => (hag x hx).trans (hl x).symm)
  simpa only [hs, Nat.add_sub_cancel] using hh

end

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem frobenius_agreement_gcd_sieve {n d : ℕ} (hn : 0 < n) (hd : d ≠ 0) (i : ℕ) :
    let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
    (g + 1) * g ≤ (2 ^ n - 1) * diffUnif n d := by
  let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
  have hdiff : g ∣ max d (2 ^ i) - min d (2 ^ i) := Nat.gcd_dvd_left _ _
  have hmod : Nat.ModEq g d (2 ^ i) := by
    rcases le_total d (2 ^ i) with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (by simpa only [max_eq_right h, min_eq_left h] using hdiff)
    · exact ((Nat.modEq_iff_dvd' h).mpr (by simpa only [max_eq_left h, min_eq_right h] using hdiff)).symm
  exact frobenius_agreement_divisor_sieve hn hd i (Nat.gcd_dvd_right _ _) hmod

end

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem frobenius_agreement_exclusion {n d : ℕ} (hn : 0 < n) (hd : d ≠ 0) (i : ℕ)
    (hbig : let g := Nat.gcd (max d (2 ^ i) - min d (2 ^ i)) (2 ^ n - 1)
      (2 ^ n - 1) * 4 < (g + 1) * g) : diffUnif n d ≠ 4 := by
  intro h
  have hs := frobenius_agreement_gcd_sieve hn hd i
  rw [h] at hs
  exact (Nat.not_lt_of_ge hs) hbig

end

section

open OMA.S_oeis_a401119

theorem twenty_agreement_tail_excluded {i : ℕ} (h0 : 1288≤i) (h1 : i<1298) :
    diffUnif 20 (twentyRefExponent i)≠4 := by
  let j : Fin 10 := ⟨i-1288,by omega⟩
  have he : 1288+j.val=i := by dsimp [j]; omega
  have h := twenty_agreement_numeric_inputs j
  rw [he] at h
  exact frobenius_agreement_exclusion (by decide) h.1 (twentyAgreementShift j.val) h.2

end

section

open OMA.S_oeis_a401119

def twentyHeldoutPairs : List (ℕ × ℕ × ℕ) :=
  [(16286,369139,964714),(841656,569900,931725),(891802,109486,511336)]

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem twenty_heldout_rows_checked :
    twentyLogRowCheck (25559,551115,twentyHeldoutPairs)=true ∧
    twentyLogRowCheck (587201,903055,twentyHeldoutPairs)=true ∧
    ((2^6*25559 : ℕ)%1048575)=587201 ∧
    packedPow 20 9 551115 7 64=903055 := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

theorem twenty_heldout_six_bounds :
    6≤diffUnif 20 25559 ∧ 6≤diffUnif 20 587201 :=
  ⟨twenty_log_collision_six twenty_heldout_rows_checked.1,
   twenty_log_collision_six twenty_heldout_rows_checked.2.1⟩

end

section

open OMA.S_oeis_a401119

theorem twenty_all_direct_reference_exclusions (i : ℕ) (hi : i<1299) : diffUnif 20 (twentyRefExponent i)≠4 := by
  by_cases h0 : i<1288
  · exact twenty_first_1288_excluded h0
  by_cases h1 : i<1298
  · exact twenty_agreement_tail_excluded (by omega) h1
  have he : i=1298 := by omega
  subst i
  rw [show twentyRefExponent 1298=25559 by decide +kernel]
  have hm := twenty_heldout_six_bounds.1
  omega

end

section

open OMA.S_oeis_a401119

def eightResidual (i : Fin 4) : ℕ := ![7,11,13,43] i

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem eight_unit_cover : ∀ d : Fin 255, d.val.gcd 255=1 →
    (∃ j : Fin 4, d.val%15=2^j.val) ∨ orbit 8 d.val = orbit 8 254 ∨
    ∃ i : Fin 4, ∃ j : Fin 8,
      d.val=(2^j.val*eightResidual i)%255 ∨ (d.val*eightResidual i)%255=2^j.val := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

theorem eight_symmetry_preserves_du {d r j : ℕ} (hd : d≠0) (hr : r≠0) (hj : j < 8)
    (h : d=(2^j*r)%255 ∨ (d*r)%255=2^j) : diffUnif 8 d=diffUnif 8 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 8 r j (by decide) hr hd
  · have hs : j+(8-j)=8 := by omega
    have hp : (d*(2^(8-j)*r))%255=1 := by
      calc
        (d*(2^(8-j)*r))%255=((d*r)*2^(8-j))%255 := by ac_rfl
        _ = (((d*r)%255)*2^(8-j))%255 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h,←pow_add,hs]; decide
    exact (diffUnif_eq_of_mod_inverse 8 d (2^(8-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hr) hp).trans
        (diffUnif_frobenius 8 r (8-j))

end

section

open OMA.S_oeis_a401119

theorem eight_orbit_of_four_witnesses (h7 : 4 < diffUnif 8 7) (h11 : 4 < diffUnif 8 11)
    (h13 : 4 < diffUnif 8 13) (h43 : 4 < diffUnif 8 43)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 254) (hu : d.gcd 255=1) (hf : diffUnif 8 d=4) :
    orbit 8 d=orbit 8 254 := by
  have hbounds := Finset.mem_Icc.mp hd
  have hlt : d<255 := by omega
  have hd0 : d≠0 := by omega
  obtain h | h | h := eight_unit_cover ⟨d,hlt⟩ hu
  · obtain ⟨j,hj⟩ := h
    have hbad := frobenius_subfield_obstruction (t:=4) (n:=8) (d:=d) (j:=j.val)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · exact h
  · obtain ⟨i,j,h⟩ := h
    have hp : ∀ k : Fin 4, eightResidual k ≠ 0 := by decide +kernel
    have cases8 : ∀ k : Fin 4, eightResidual k = 7 ∨ eightResidual k = 11 ∨
        eightResidual k = 13 ∨ eightResidual k = 43 := by decide +kernel
    have hex : 4 < diffUnif 8 (eightResidual i) := by
      rcases cases8 i with hi | hi | hi | hi
      · rw [hi]; exact h7
      · rw [hi]; exact h11
      · rw [hi]; exact h13
      · rw [hi]; exact h43
    have hs := eight_symmetry_preserves_du hd0 (hp i) j.isLt h
    rw [←hs,hf] at hex
    exact (Nat.lt_irrefl 4 hex).elim

end

section

open OMA.S_oeis_a401119
variable {K : Type*} [Field K] [CharP K 2]

theorem exists_nontrivial_fifth_root_256 :
    ∃ b : GaloisField 2 8, b ≠ 1 ∧ b ^ 5 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdiv : 5 ∣ Nat.card (GaloisField 2 8)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 8 (by decide : (8 : ℕ) ≠ 0)]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 8)ˣ) 5 hdiv
  refine ⟨(u : GaloisField 2 8), ?_, ?_⟩
  · intro h
    have h1 : u = 1 := Units.ext h
    simp [h1] at hu
  · have h5 : u ^ 5 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 8)ˣ => (v : GaloisField 2 8)) h5
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

end

section

variable {K : Type*} [Field K] [CharP K 2]

def asTraceSum (n : ℕ) (x : K) : K := ∑ i ∈ Finset.range n, x^(2^i)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem algebraMap_trace_eq_asTraceSum {n : ℕ} (hn : n≠0) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)=
      asTraceSum n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,GaloisField.finrank 2 hn,Nat.card_zmod,asTraceSum]

end

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem asTraceSum_succ (n : ℕ) (x : K) :
    asTraceSum (n+1) x=asTraceSum n x+x^(2^n) := Finset.sum_range_succ _ _

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

end

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

end

section

variable {K : Type*} [Field K] [CharP K 2]

def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

end

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

end

section

open OMA.S_oeis_a401119

theorem gf256_symbolic_basis : ∃ b t : GaloisField 2 8,
    b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 ∧ t ^ 2 + t = b := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact ⟨b, t, hb, ht⟩

end

section

open OMA.S_oeis_a401119

theorem six_fiber_of_three_pairs {K : Type*} [Field K] [CharP K 2] [Finite K]
    (d : ℕ) (y r s t : K)
    (hr : (r + 1) ^ d + r ^ d = y) (hs : (s + 1) ^ d + s ^ d = y)
    (ht : (t + 1) ^ d + t ^ d = y)
    (hrs : r ^ 2 + r ≠ s ^ 2 + s) (hrt : r ^ 2 + r ≠ t ^ 2 + t)
    (hst : s ^ 2 + s ≠ t ^ 2 + t) : 6 ≤ (differenceFiber d (1 : K) y).ncard := by
  classical
  let p := fun x : K => x ^ 2 + x
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hflip (x : K) : p (x + 1) = p x := by
    dsimp only [p]
    linear_combination (x + 1) * hchar
  have hself (x : K) : x ≠ x + 1 := by
    intro he
    exact zero_ne_one (add_left_cancel ((add_zero x).trans he))
  have hpairs (x y : K) (h : p x ≠ p y) :
      x ≠ y ∧ x ≠ y + 1 ∧ x + 1 ≠ y ∧ x + 1 ≠ y + 1 := by
    refine ⟨fun he => h (congrArg p he), fun he => h ((congrArg p he).trans (hflip y)),
      fun he => h ((hflip x).symm.trans (congrArg p he)), ?_⟩
    exact fun he => h ((hflip x).symm.trans ((congrArg p he).trans (hflip y)))
  obtain ⟨h02, h03, h12, h13⟩ := hpairs r s hrs
  obtain ⟨h04, h05, h14, h15⟩ := hpairs r t hrt
  obtain ⟨h24, h25, h34, h35⟩ := hpairs s t hst
  have h0 : r ∉ ({r + 1, s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself r, h02, h03, h04, h05⟩
  have h1 : r + 1 ∉ ({s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have h2 : s ∉ ({s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself s, h24, h25⟩
  have h3 : s + 1 ∉ ({t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({r, r + 1, s, s + 1, t, t + 1} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_pair (hself t)]
  have hswap (x : K) (h : (x + 1) ^ d + x ^ d = y) :
      ((x + 1) + 1) ^ d + (x + 1) ^ d = y := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact h
  have hsub : ({r, r + 1, s, s + 1, t, t + 1} : Set K) ⊆ differenceFiber d 1 y := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr
    · exact hswap r hr
    · exact hs
    · exact hswap s hs
    · exact ht
    · exact hswap t ht
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

end

section

open OMA.S_oeis_a401119

theorem six_le_diffUnif_eight_seven : 6 ≤ diffUnif 8 7 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 7 = u ^ (2 ^ 2) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 7 + u ^ 7 = (u ^ (2 ^ 2) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 2) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 7 1 (b * t + t + b ^ 2) one_ne_zero)
  apply six_fiber_of_three_pairs 7 (b * t + t + b ^ 2) (b * t) (b ^ 2 * t + b) (b ^ 2 * t + b * t + b)
  · have s1 : (b * t) ^ 2 = (b ^ 2 * t + b ^ 3) := by
      linear_combination (b ^ 2) * ht + (-b ^ 2 * t) * hchar
    have s2 : (b * t) ^ 4 = (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) := by
      calc
        _ = ((b * t) ^ 2) ^ 2 := pow_mul (b * t) 2 2
        _ = (b ^ 2 * t + b ^ 3) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (t) * hchar
    calc
      _ = ((b * t) ^ (2 ^ 2) + 1) * ((b * t) ^ (2 ^ 1) + 1) * ((b * t) + 1) + ((b * t) ^ (2 ^ 2)) * ((b * t) ^ (2 ^ 1)) * (b * t) := hsplit (b * t)
      _ = ((b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) + 1) * ((b ^ 2 * t + b ^ 3) + 1) * ((b * t) + 1) + (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) * (b ^ 2 * t + b ^ 3) * (b * t) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 6 * t + 2 * b ^ 5 * t + 2 * b ^ 4 * t + 2 * b ^ 3 * t + 2 * b ^ 7 + b ^ 5 + 4 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + b) * ht + (3 * b ^ 2 * t + b * t - 2 * t + 2 * b ^ 4 - 2 * b ^ 3 + b ^ 2 + 3 * b) * hb + (-b ^ 3 * t + b * t + t + b ^ 3 - 2 * b ^ 2 - b + 1) * hchar
  · have s1 : (b ^ 2 * t + b) ^ 2 = (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) := by
      linear_combination (b ^ 4) * ht + (-t + b - 1) * hb + (b ^ 3 * t) * hchar
    have s2 : (b ^ 2 * t + b) ^ 4 = (b ^ 3 * t + 1) := by
      calc
        _ = ((b ^ 2 * t + b) ^ 2) ^ 2 := pow_mul (b ^ 2 * t + b) 2 2
        _ = (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 6 + 2 * b ^ 5 + 3 * b ^ 4 + 4 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (-b ^ 2 * t + b * t - t + b ^ 3 + b ^ 2 + b + 2) * hb + (b ^ 2 * t + t - b ^ 3 - b - 1) * hchar
    calc
      _ = ((b ^ 2 * t + b) ^ (2 ^ 2) + 1) * ((b ^ 2 * t + b) ^ (2 ^ 1) + 1) * ((b ^ 2 * t + b) + 1) + ((b ^ 2 * t + b) ^ (2 ^ 2)) * ((b ^ 2 * t + b) ^ (2 ^ 1)) * (b ^ 2 * t + b) := hsplit (b ^ 2 * t + b)
      _ = ((b ^ 3 * t + 1) + 1) * ((b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b) + 1) + (b ^ 3 * t + 1) * (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) * (b ^ 2 * t + b) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 8 * t + 2 * b ^ 7 * t + 2 * b ^ 6 * t + 2 * b ^ 5 * t - 2 * b ^ 8 + 2 * b ^ 7 + b ^ 6 + 7 * b ^ 5 + 6 * b ^ 4 + 4 * b ^ 3 + 3 * b ^ 2) * ht + (2 * b ^ 5 * t + 2 * b ^ 4 * t - 4 * b ^ 3 * t + 3 * b ^ 2 * t - 9 * b * t + 11 * t - 2 * b ^ 5 + 4 * b ^ 4 - b ^ 3 + 6 * b ^ 2 - b - 4) * hb + (b ^ 3 * t + b ^ 2 * t + b * t - 5 * t + 3 * b ^ 3 + 5 * b + 4) * hchar
  · have s1 : (b ^ 2 * t + b * t + b) ^ 2 = (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) := by
      linear_combination (b ^ 4 + 2 * b ^ 3 + b ^ 2) * ht + (-t + b + 1) * hb + (b ^ 2 * t - b ^ 3 - b ^ 2 - b - 1) * hchar
    have s2 : (b ^ 2 * t + b * t + b) ^ 4 = (b ^ 2 * t + b * t + t + b) := by
      calc
        _ = ((b ^ 2 * t + b * t + b) ^ 2) ^ 2 := pow_mul (b ^ 2 * t + b * t + b) 2 2
        _ = (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t + b * t - 2 * t + b ^ 3 + 3 * b - 1) * hb + (2 * b ^ 3 * t + t + b ^ 2 - b + 1) * hchar
    calc
      _ = ((b ^ 2 * t + b * t + b) ^ (2 ^ 2) + 1) * ((b ^ 2 * t + b * t + b) ^ (2 ^ 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + ((b ^ 2 * t + b * t + b) ^ (2 ^ 2)) * ((b ^ 2 * t + b * t + b) ^ (2 ^ 1)) * (b ^ 2 * t + b * t + b) := hsplit (b ^ 2 * t + b * t + b)
      _ = ((b ^ 2 * t + b * t + t + b) + 1) * ((b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + (b ^ 2 * t + b * t + t + b) * (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) * (b ^ 2 * t + b * t + b) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 7 * t + 4 * b ^ 6 * t + 6 * b ^ 5 * t + 8 * b ^ 4 * t + 8 * b ^ 3 * t + 6 * b ^ 2 * t + 2 * b * t + 6 * b ^ 6 + 8 * b ^ 5 + 9 * b ^ 4 + 11 * b ^ 3 + 10 * b ^ 2 + 6 * b + 1) * ht + (2 * b ^ 4 * t + 2 * b ^ 3 * t + 8 * b * t - t + 6 * b ^ 3 + 2 * b ^ 2 + 3 * b + 4) * hb + (-2 * b * t + t - b ^ 3 - b - 1) * hchar
  · apply hneq (c := b ^ 2 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 6 * t - b ^ 5 * t + b ^ 3 * t + b ^ 2 * t - b ^ 7 + b ^ 6 - b ^ 5 - 3 * b ^ 4 - 2 * b ^ 3 - b ^ 2 + b) * ht + (-4 * b ^ 2 * t + 4 * b * t + 2 * t - b ^ 4 + 2 * b ^ 3 - 2 * b ^ 2 - 3 * b + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - 4 * b * t - t + 2 * b ^ 2 + b - 1) * hchar
  · apply hneq (c := t + b ^ 3 + b)
    linear_combination (-b ^ 4 * t - 2 * b ^ 3 * t - b ^ 7 - 2 * b ^ 6 - b ^ 5 - b ^ 4 - 3 * b ^ 2) * ht + (b ^ 3 * t - b ^ 2 * t - 3 * b * t - b ^ 4 - b ^ 3 + b ^ 2 - b + 1) * hb + (3 * b ^ 2 * t + b * t - 2 * b ^ 3 - b ^ 2 - 1) * hchar
  · apply hneq (c := b ^ 3 * t + b * t + t + b ^ 2 + 1)
    linear_combination (-2 * b ^ 6 * t - b ^ 5 * t - 2 * b ^ 4 * t - 3 * b ^ 3 * t - b ^ 2 * t + 2 * b ^ 6 - 3 * b ^ 5 - b ^ 3 - 3 * b ^ 2 - b) * ht + (-2 * b ^ 3 * t - b ^ 2 * t + 4 * b * t - 6 * t + 2 * b ^ 3 - 5 * b ^ 2 + 3 * b - 1) * hb + (2 * b ^ 3 * t + 2 * b ^ 2 * t + b * t + 3 * t - b ^ 3 + b ^ 2 - b) * hchar

end

section

open OMA.S_oeis_a401119

theorem six_le_diffUnif_eight_eleven : 6 ≤ diffUnif 8 11 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 11 = u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 11 + u ^ 11 = (u ^ (2 ^ 3) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 11 1 (b + 1) one_ne_zero)
  apply six_fiber_of_three_pairs 11 (b + 1) (b ^ 2) (t + b ^ 3) (t + b ^ 3 + b)
  · have s1 : (b ^ 2) ^ 2 = (b ^ 3 + b ^ 2 + b + 1) := by
      linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    have s2 : (b ^ 2) ^ 4 = (b ^ 3) := by
      calc
        _ = ((b ^ 2) ^ 2) ^ 2 := pow_mul (b ^ 2) 2 2
        _ = (b ^ 3 + b ^ 2 + b + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 2 + b + 1) * hb
    have s3 : (b ^ 2) ^ 8 = (b) := by
      calc
        _ = ((b ^ 2) ^ 4) ^ 2 := pow_mul (b ^ 2) 4 2
        _ = (b ^ 3) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (b ^ 2 - b) * hb
    calc
      _ = ((b ^ 2) ^ (2 ^ 3) + 1) * ((b ^ 2) ^ (2 ^ 1) + 1) * ((b ^ 2) + 1) + ((b ^ 2) ^ (2 ^ 3)) * ((b ^ 2) ^ (2 ^ 1)) * (b ^ 2) := hsplit (b ^ 2)
      _ = ((b) + 1) * ((b ^ 3 + b ^ 2 + b + 1) + 1) * ((b ^ 2) + 1) + (b) * (b ^ 3 + b ^ 2 + b + 1) * (b ^ 2) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * b ^ 2 + b + 1) * hb + (b ^ 3) * hchar
  · have s1 : (t + b ^ 3) ^ 2 = (t) := by
      linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t - t + b) * hchar
    have s2 : (t + b ^ 3) ^ 4 = (t + b) := by
      calc
        _ = ((t + b ^ 3) ^ 2) ^ 2 := pow_mul (t + b ^ 3) 2 2
        _ = (t) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (-t) * hchar
    have s3 : (t + b ^ 3) ^ 8 = (t + b ^ 2 + b) := by
      calc
        _ = ((t + b ^ 3) ^ 4) ^ 2 := pow_mul (t + b ^ 3) 4 2
        _ = (t + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (b * t - t) * hchar
    calc
      _ = ((t + b ^ 3) ^ (2 ^ 3) + 1) * ((t + b ^ 3) ^ (2 ^ 1) + 1) * ((t + b ^ 3) + 1) + ((t + b ^ 3) ^ (2 ^ 3)) * ((t + b ^ 3) ^ (2 ^ 1)) * (t + b ^ 3) := hsplit (t + b ^ 3)
      _ = ((t + b ^ 2 + b) + 1) * ((t) + 1) * ((t + b ^ 3) + 1) + (t + b ^ 2 + b) * (t) * (t + b ^ 3) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * t + 2 * b ^ 3 + 2 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t + b + 2) * hb + (-b ^ 3 * t - b ^ 2 * t + t - b - 1) * hchar
  · have s1 : (t + b ^ 3 + b) ^ 2 = (t + b ^ 2) := by
      linear_combination (1) * ht + (b ^ 2 - b + 2) * hb + (b ^ 3 * t + b * t - t - b ^ 3 - b ^ 2 - 1) * hchar
    have s2 : (t + b ^ 3 + b) ^ 4 = (t + b ^ 3 + b ^ 2 + 1) := by
      calc
        _ = ((t + b ^ 3 + b) ^ 2) ^ 2 := pow_mul (t + b ^ 3 + b) 2 2
        _ = (t + b ^ 2) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t - t - b ^ 3 - b ^ 2 - 1) * hchar
    have s3 : (t + b ^ 3 + b) ^ 8 = (t + b ^ 3 + b ^ 2 + b) := by
      calc
        _ = ((t + b ^ 3 + b) ^ 4) ^ 2 := pow_mul (t + b ^ 3 + b) 4 2
        _ = (t + b ^ 3 + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (b ^ 2 + b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + 1) * hchar
    calc
      _ = ((t + b ^ 3 + b) ^ (2 ^ 3) + 1) * ((t + b ^ 3 + b) ^ (2 ^ 1) + 1) * ((t + b ^ 3 + b) + 1) + ((t + b ^ 3 + b) ^ (2 ^ 3)) * ((t + b ^ 3 + b) ^ (2 ^ 1)) * (t + b ^ 3 + b) := hsplit (t + b ^ 3 + b)
      _ = ((t + b ^ 3 + b ^ 2 + b) + 1) * ((t + b ^ 2) + 1) * ((t + b ^ 3 + b) + 1) + (t + b ^ 3 + b ^ 2 + b) * (t + b ^ 2) * (t + b ^ 3 + b) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * t + 4 * b ^ 3 + 4 * b ^ 2 + 4 * b + 1) * ht + (2 * b ^ 2 * t + 4 * b * t + 2 * b ^ 4 + 3 * b ^ 2 + 4) * hb + (-2 * b ^ 2 * t - b * t + t + b ^ 3 - b - 2) * hchar
  · apply hneq (c := b ^ 3 + b)
    linear_combination (-b ^ 3 - b) * ht + (-2 * b ^ 2 * t + 2 * b * t - 2 * t - b ^ 5 + b ^ 4 - b ^ 2 + 3 * b - 5) * hb + (b ^ 3 * t + b ^ 2 * t + t + 2 * b ^ 3 + b ^ 2 + b + 2) * hchar
  · apply hneq (c := b ^ 2 + b)
    linear_combination (-b ^ 2 - b) * ht + (-2 * b * t - b ^ 4 - b + 1) * hb + (b * t - b ^ 3 - b ^ 2 - 1) * hchar
  · apply hneq (c := b ^ 2 + 1)
    linear_combination (-2 * b ^ 2 + 2 * b - 3) * hb + (-b ^ 3 * t - b * t + b ^ 3 + b ^ 2 + 1) * hchar

end

section

open OMA.S_oeis_a401119
variable {K : Type*} [Field K] [CharP K 2]

theorem kasami_thirteen_derivative_polynomial (x : K) :
    (x + 1) ^ 13 + x ^ 13 =
      (x ^ 2 + x) ^ 4 * (x ^ 2 + x) ^ 2 + (x ^ 2 + x) ^ 4 * (x ^ 2 + x) +
        (x ^ 2 + x) ^ 2 + (x ^ 2 + x) + 1 := by
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  linear_combination (x ^ 13 + 6 * x ^ 12 + 36 * x ^ 11 + 135 * x ^ 10 + 345 * x ^ 9 + 631 * x ^ 8 + 850 * x ^ 7 + 855 * x ^ 6 + 643 * x ^ 5 + 357 * x ^ 4 + 142 * x ^ 3 + 38 * x ^ 2 + 6 * x) * hchar

end

section

open OMA.S_oeis_a401119
variable {K : Type*} [Field K] [CharP K 2]

theorem kasami_six_fiber_certificate [Finite K] (b t : K)
    (hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0) (ht : t ^ 2 + t = b) :
    6 ≤ (differenceFiber 13 (1 : K) (b ^ 2)).ncard := by
  classical
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hneq {x y c : K} (h : (x - y) * c = 1) : x ≠ y := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hD0 : ((t) + 1) ^ 13 + (t) ^ 13 = b ^ 2 := by
    have hz : (t) ^ 2 + (t) = (b) := by
      linear_combination (1) * ht
    have hz4 : (b) ^ 4 = (b ^ 3 + b ^ 2 + b + 1) := by
      calc
        (b) ^ 4 = ((b) ^ 2) ^ 2 := by ring
        _ = (b ^ 2) ^ 2 := by rfl
        _ = (b ^ 3 + b ^ 2 + b + 1) := by
          linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4]
    linear_combination (b + 1) * hb
  have hD1 : ((t + 1) + 1) ^ 13 + (t + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD0
  have hD2 : ((t + b ^ 4) + 1) ^ 13 + (t + b ^ 4) ^ 13 = b ^ 2 := by
    have hz : (t + b ^ 4) ^ 2 + (t + b ^ 4) = (b ^ 2 + 1) := by
      linear_combination (1) * ht + (2 * t + b ^ 4 - b ^ 3 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t - t - b ^ 2 - 1) * hchar
    have hz2 : (b ^ 2 + 1) ^ 2 = (b ^ 3 + b ^ 2 + b) := by
      linear_combination (1) * hb + (-b ^ 3 - b) * hchar
    have hz4 : (b ^ 2 + 1) ^ 4 = (b ^ 3 + 1) := by
      calc
        (b ^ 2 + 1) ^ 4 = ((b ^ 2 + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 3 + b ^ 2 + b) ^ 2 := by rw [hz2]
        _ = (b ^ 3 + 1) := by
          linear_combination (b ^ 2 + b + 1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 2 + b - 1) * hb + (b ^ 3 + b ^ 2 + b + 2) * hchar
  have hD3 : ((t + b ^ 4 + 1) + 1) ^ 13 + (t + b ^ 4 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD2
  have hD4 : ((b ^ 2 * t + b ^ 3) + 1) ^ 13 + (b ^ 2 * t + b ^ 3) ^ 13 = b ^ 2 := by
    have hz : (b ^ 2 * t + b ^ 3) ^ 2 + (b ^ 2 * t + b ^ 3) = (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) := by
      linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (b ^ 2 * t + t) * hchar
    have hz2 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2 = (b ^ 2 * t + b * t + t + b ^ 3 + 1) := by
      linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t - b * t + 2 * t + b ^ 3 + b + 2) * hb + (-b ^ 2 * t - t - b ^ 3 - 1) * hchar
    have hz4 : (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = (b ^ 3 * t + b * t + b ^ 3) := by
      calc
        (b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 4 = ((b ^ 3 * t + b * t + t + b ^ 3 + b + 1) ^ 2) ^ 2 := by ring
        _ = (b ^ 2 * t + b * t + t + b ^ 3 + 1) ^ 2 := by rw [hz2]
        _ = (b ^ 3 * t + b * t + b ^ 3) := by
          linear_combination (b ^ 4 + 2 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t - t + b ^ 2 + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - b * t + t + b ^ 3) * hchar
    rw [kasami_thirteen_derivative_polynomial, hz, hz4, hz2]
    linear_combination (b ^ 6 + b ^ 5 + 3 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 2 * b) * ht + (2 * b ^ 2 * t - 2 * b * t + 2 * t + b ^ 3 + 2 * b ^ 2 + 1) * hb + (-b ^ 2 * t + b * t + b ^ 3 - b ^ 2 + 1) * hchar
  have hD5 : ((b ^ 2 * t + b ^ 3 + 1) + 1) ^ 13 + (b ^ 2 * t + b ^ 3 + 1) ^ 13 = b ^ 2 := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact hD4
  have h01 : (t) ≠ (t + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h02 : (t) ≠ (t + b ^ 4) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h03 : (t) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (-1) * hchar
  have h04 : (t) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h05 : (t) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (-b ^ 2 * t - b * t - t + b ^ 2 + b - 1) * hchar
  have h12 : (t + 1) ≠ (t + b ^ 4) := by
    apply hneq (c := b ^ 3 + b + 1)
    linear_combination (-b ^ 3 + b ^ 2 - b) * hb + (b ^ 3 + b) * hchar
  have h13 : (t + 1) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := b)
    linear_combination (-b + 1) * hb + (-1) * hchar
  have h14 : (t + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b * t + t + 1)
    linear_combination (-b ^ 4 - b ^ 3 + b + 1) * ht + (-b * t + t - b) * hb + (b ^ 2 + b) * hchar
  have h15 : (t + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 3 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 5 - b ^ 2 + b + 1) * ht + (-b ^ 2 * t + b * t - t - 2 * b ^ 2 + 2 * b - 1) * hb + (b ^ 2 * t + b ^ 2) * hchar
  have h23 : (t + b ^ 4) ≠ (t + b ^ 4 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have h24 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h25 : (t + b ^ 4) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-2 * b ^ 2 * t - t - b ^ 3 - b - 2) * hchar
  have h34 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3) := by
    apply hneq (c := b ^ 2 * t + b ^ 3 + 1)
    linear_combination (-b ^ 4 + b ^ 2) * ht + (b ^ 2 * t - 3 * b * t + 3 * t + b ^ 3 - 2 * b ^ 2 + 2) * hb + (-b ^ 2 * t - t - b - 1) * hchar
  have h35 : (t + b ^ 4 + 1) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := b * t + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 + b) * ht + (b * t - 3 * t + b ^ 2 - b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + b * t + 2 * t + b ^ 2 + b) * hchar
  have h45 : (b ^ 2 * t + b ^ 3) ≠ (b ^ 2 * t + b ^ 3 + 1) := by
    apply hneq (c := 1)
    linear_combination (-1) * hchar
  have hnot0 : (t) ∉ ({(t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h01, h02, h03, h04, h05⟩
  have hnot1 : (t + 1) ∉ ({(t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have hnot2 : (t + b ^ 4) ∉ ({(t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h23, h24, h25⟩
  have hnot3 : (t + b ^ 4 + 1) ∉ ({(b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnot1, Set.ncard_insert_of_notMem hnot2, Set.ncard_insert_of_notMem hnot3, Set.ncard_pair h45]
  have hsub : ({(t), (t + 1), (t + b ^ 4), (t + b ^ 4 + 1), (b ^ 2 * t + b ^ 3), (b ^ 2 * t + b ^ 3 + 1)} : Set K) ⊆ differenceFiber 13 1 (b ^ 2) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hD0
    · exact hD1
    · exact hD2
    · exact hD3
    · exact hD4
    · exact hD5
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

end

end MathFleet.W23.A401119
