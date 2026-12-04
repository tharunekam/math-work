import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Power
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_461 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^461+x^461=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 772)^1=V 772 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 772 772 772 56 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 772 56 772 2274 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 772 2274 2274 2553 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 772 2553 772 3125 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 772 3125 3125 1937 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 772 1937 1937 427 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_56 := phi13_pow_step ι ζ hζ 772 427 427 1103 28 28 p0_28 p0_28 (by decide +kernel)
  have p0_57 := phi13_pow_step ι ζ hζ 772 1103 772 90 56 1 p0_56 p0_1 (by decide +kernel)
  have p0_114 := phi13_pow_step ι ζ hζ 772 90 90 3771 57 57 p0_57 p0_57 (by decide +kernel)
  have p0_115 := phi13_pow_step ι ζ hζ 772 3771 772 2188 114 1 p0_114 p0_1 (by decide +kernel)
  have p0_230 := phi13_pow_step ι ζ hζ 772 2188 2188 594 115 115 p0_115 p0_115 (by decide +kernel)
  have p0_460 := phi13_pow_step ι ζ hζ 772 594 594 3803 230 230 p0_230 p0_230 (by decide +kernel)
  have p0_461 := phi13_pow_step ι ζ hζ 772 3803 772 2313 460 1 p0_460 p0_1 (by decide +kernel)
  have p1_1 : (V 773)^1=V 773 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 773 773 773 57 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 773 57 773 3039 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 773 3039 3039 3200 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 773 3200 773 466 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 773 466 466 3825 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 773 3825 3825 2140 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_56 := phi13_pow_step ι ζ hζ 773 2140 2140 3247 28 28 p1_28 p1_28 (by decide +kernel)
  have p1_57 := phi13_pow_step ι ζ hζ 773 3247 773 4029 56 1 p1_56 p1_1 (by decide +kernel)
  have p1_114 := phi13_pow_step ι ζ hζ 773 4029 4029 2043 57 57 p1_57 p1_57 (by decide +kernel)
  have p1_115 := phi13_pow_step ι ζ hζ 773 2043 773 2728 114 1 p1_114 p1_1 (by decide +kernel)
  have p1_230 := phi13_pow_step ι ζ hζ 773 2728 2728 1634 115 115 p1_115 p1_115 (by decide +kernel)
  have p1_460 := phi13_pow_step ι ζ hζ 773 1634 1634 2907 230 230 p1_230 p1_230 (by decide +kernel)
  have p1_461 := phi13_pow_step ι ζ hζ 773 2907 773 3033 460 1 p1_460 p1_1 (by decide +kernel)
  have p2_1 : (V 1090)^1=V 1090 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 1090 1090 1090 3963 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 1090 3963 1090 3527 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 1090 3527 3527 3424 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 1090 3424 1090 886 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 1090 886 886 2755 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 1090 2755 2755 3544 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_56 := phi13_pow_step ι ζ hζ 1090 3544 3544 3125 28 28 p2_28 p2_28 (by decide +kernel)
  have p2_57 := phi13_pow_step ι ζ hζ 1090 3125 1090 180 56 1 p2_56 p2_1 (by decide +kernel)
  have p2_114 := phi13_pow_step ι ζ hζ 1090 180 180 1298 57 57 p2_57 p2_57 (by decide +kernel)
  have p2_115 := phi13_pow_step ι ζ hζ 1090 1298 1090 1548 114 1 p2_114 p2_1 (by decide +kernel)
  have p2_230 := phi13_pow_step ι ζ hζ 1090 1548 1548 240 115 115 p2_115 p2_115 (by decide +kernel)
  have p2_460 := phi13_pow_step ι ζ hζ 1090 240 240 2813 230 230 p2_230 p2_230 (by decide +kernel)
  have p2_461 := phi13_pow_step ι ζ hζ 1090 2813 1090 15 460 1 p2_460 p2_1 (by decide +kernel)
  have p3_1 : (V 1091)^1=V 1091 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 1091 1091 1091 3962 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 1091 3962 1091 1791 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 1091 1791 1791 2568 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 1091 2568 1091 690 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 1091 690 690 1318 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 1091 1318 1318 1180 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_56 := phi13_pow_step ι ζ hζ 1091 1180 1180 466 28 28 p3_28 p3_28 (by decide +kernel)
  have p3_57 := phi13_pow_step ι ζ hζ 1091 466 1091 304 56 1 p3_56 p3_1 (by decide +kernel)
  have p3_114 := phi13_pow_step ι ζ hζ 1091 304 304 1288 57 57 p3_57 p3_57 (by decide +kernel)
  have p3_115 := phi13_pow_step ι ζ hζ 1091 1288 1091 3507 114 1 p3_114 p3_1 (by decide +kernel)
  have p3_230 := phi13_pow_step ι ζ hζ 1091 3507 3507 1935 115 115 p3_115 p3_115 (by decide +kernel)
  have p3_460 := phi13_pow_step ι ζ hζ 1091 1935 1935 255 230 230 p3_230 p3_230 (by decide +kernel)
  have p3_461 := phi13_pow_step ι ζ hζ 1091 255 1091 735 460 1 p3_460 p3_1 (by decide +kernel)
  have p4_1 : (V 2096)^1=V 2096 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 2096 2096 2096 1792 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 2096 1792 2096 3643 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 2096 3643 3643 2021 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 2096 2021 2096 2829 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 2096 2829 2829 633 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 2096 633 633 2718 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_56 := phi13_pow_step ι ζ hζ 2096 2718 2718 886 28 28 p4_28 p4_28 (by decide +kernel)
  have p4_57 := phi13_pow_step ι ζ hζ 2096 886 2096 2431 56 1 p4_56 p4_1 (by decide +kernel)
  have p4_114 := phi13_pow_step ι ζ hζ 2096 2431 2431 2210 57 57 p4_57 p4_57 (by decide +kernel)
  have p4_115 := phi13_pow_step ι ζ hζ 2096 2210 2096 3140 114 1 p4_114 p4_1 (by decide +kernel)
  have p4_230 := phi13_pow_step ι ζ hζ 2096 3140 3140 3439 115 115 p4_115 p4_115 (by decide +kernel)
  have p4_460 := phi13_pow_step ι ζ hζ 2096 3439 3439 2338 230 230 p4_230 p4_230 (by decide +kernel)
  have p4_461 := phi13_pow_step ι ζ hζ 2096 2338 2096 1061 460 1 p4_460 p4_1 (by decide +kernel)
  have p5_1 : (V 2097)^1=V 2097 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 2097 2097 2097 1793 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 2097 1793 2097 266 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 2097 266 266 76 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 2097 76 2097 3359 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 2097 3359 3359 989 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 2097 989 989 3716 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_56 := phi13_pow_step ι ζ hζ 2097 3716 3716 690 28 28 p5_28 p5_28 (by decide +kernel)
  have p5_57 := phi13_pow_step ι ζ hζ 2097 690 2097 3965 56 1 p5_56 p5_1 (by decide +kernel)
  have p5_114 := phi13_pow_step ι ζ hζ 2097 3965 3965 2054 57 57 p5_57 p5_57 (by decide +kernel)
  have p5_115 := phi13_pow_step ι ζ hζ 2097 2054 2097 1364 114 1 p5_114 p5_1 (by decide +kernel)
  have p5_230 := phi13_pow_step ι ζ hζ 2097 1364 1364 3687 115 115 p5_115 p5_115 (by decide +kernel)
  have p5_460 := phi13_pow_step ι ζ hζ 2097 3687 3687 2378 230 230 p5_230 p5_230 (by decide +kernel)
  have p5_461 := phi13_pow_step ι ζ hζ 2097 2378 2097 1781 460 1 p5_460 p5_1 (by decide +kernel)
  have a0 : V 772+1=V 773 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 772 1 773 (by decide +kernel)
  have d0 : (V 772+1)^461+(V 772)^461=V 720 := by
    rw [a0]
    change (phi13WordVal ι ζ 773)^461+(phi13WordVal ι ζ 772)^461=phi13WordVal ι ζ 720
    rw [p1_461,p0_461]
    exact phi13_add_words ι ζ 3033 2313 720 (by decide +kernel)
  have d1 : (V 773+1)^461+(V 773)^461=V 720 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 1090+1=V 1091 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 1090 1 1091 (by decide +kernel)
  have d2 : (V 1090+1)^461+(V 1090)^461=V 720 := by
    rw [a2]
    change (phi13WordVal ι ζ 1091)^461+(phi13WordVal ι ζ 1090)^461=phi13WordVal ι ζ 720
    rw [p3_461,p2_461]
    exact phi13_add_words ι ζ 735 15 720 (by decide +kernel)
  have d3 : (V 1091+1)^461+(V 1091)^461=V 720 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 2096+1=V 2097 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2096 1 2097 (by decide +kernel)
  have d4 : (V 2096+1)^461+(V 2096)^461=V 720 := by
    rw [a4]
    change (phi13WordVal ι ζ 2097)^461+(phi13WordVal ι ζ 2096)^461=phi13WordVal ι ζ 720
    rw [p5_461,p4_461]
    exact phi13_add_words ι ζ 1781 1061 720 (by decide +kernel)
  have d5 : (V 2097+1)^461+(V 2097)^461=V 720 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 772,V 773,V 1090,V 1091,V 2096,V 2097]
  have hmem (i : Fin 6) : (f i+1)^461+(f i)^461=V 720 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 773 772 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 1090 772 1862 809 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 1090 773 1863 1329 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 1091 772 1863 1329 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 1091 773 1862 809 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 1091 1090 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 2096 772 2868 1224 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 2096 773 2869 2580 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 2096 1090 3186 4024 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 2096 1091 3187 1916 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 2097 772 2869 2580 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 2097 773 2868 1224 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 2097 1090 3187 1916 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 2097 1091 3186 4024 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 2097 2096 1 1 (by decide +kernel) (by decide +kernel)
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

end MathFleet.W23.A401119
