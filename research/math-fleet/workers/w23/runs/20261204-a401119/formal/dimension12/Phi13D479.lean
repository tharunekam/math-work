import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Power
import Mathlib

namespace MathFleet.W23.A401119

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

end MathFleet.W23.A401119
