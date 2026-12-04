import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Power
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_89 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^89+x^89=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 3834)^1=V 3834 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 3834 3834 3834 2073 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 3834 2073 2073 833 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_5 := phi13_pow_step ι ζ hζ 3834 833 3834 256 4 1 p0_4 p0_1 (by decide +kernel)
  have p0_10 := phi13_pow_step ι ζ hζ 3834 256 256 8 5 5 p0_5 p0_5 (by decide +kernel)
  have p0_11 := phi13_pow_step ι ζ hζ 3834 8 3834 2092 10 1 p0_10 p0_1 (by decide +kernel)
  have p0_22 := phi13_pow_step ι ζ hζ 3834 2092 2092 1616 11 11 p0_11 p0_11 (by decide +kernel)
  have p0_44 := phi13_pow_step ι ζ hζ 3834 1616 1616 3679 22 22 p0_22 p0_22 (by decide +kernel)
  have p0_88 := phi13_pow_step ι ζ hζ 3834 3679 3679 3082 44 44 p0_44 p0_44 (by decide +kernel)
  have p0_89 := phi13_pow_step ι ζ hζ 3834 3082 3834 4025 88 1 p0_88 p0_1 (by decide +kernel)
  have p1_1 : (V 3835)^1=V 3835 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 3835 3835 3835 2072 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 3835 2072 2072 832 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_5 := phi13_pow_step ι ζ hζ 3835 832 3835 3258 4 1 p1_4 p1_1 (by decide +kernel)
  have p1_10 := phi13_pow_step ι ζ hζ 3835 3258 3258 1990 5 5 p1_5 p1_5 (by decide +kernel)
  have p1_11 := phi13_pow_step ι ζ hζ 3835 1990 3835 1338 10 1 p1_10 p1_1 (by decide +kernel)
  have p1_22 := phi13_pow_step ι ζ hζ 3835 1338 1338 1484 11 11 p1_11 p1_11 (by decide +kernel)
  have p1_44 := phi13_pow_step ι ζ hζ 3835 1484 1484 3877 22 22 p1_22 p1_22 (by decide +kernel)
  have p1_88 := phi13_pow_step ι ζ hζ 3835 3877 3877 1721 44 44 p1_44 p1_44 (by decide +kernel)
  have p1_89 := phi13_pow_step ι ζ hζ 3835 1721 3835 3954 88 1 p1_88 p1_1 (by decide +kernel)
  have p2_1 : (V 4084)^1=V 4084 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 4084 4084 4084 2117 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 4084 2117 2117 3566 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_5 := phi13_pow_step ι ζ hζ 4084 3566 4084 73 4 1 p2_4 p2_1 (by decide +kernel)
  have p2_10 := phi13_pow_step ι ζ hζ 4084 73 73 4030 5 5 p2_5 p2_5 (by decide +kernel)
  have p2_11 := phi13_pow_step ι ζ hζ 4084 4030 4084 2798 10 1 p2_10 p2_1 (by decide +kernel)
  have p2_22 := phi13_pow_step ι ζ hζ 4084 2798 2798 2441 11 11 p2_11 p2_11 (by decide +kernel)
  have p2_44 := phi13_pow_step ι ζ hζ 4084 2441 2441 587 22 22 p2_22 p2_22 (by decide +kernel)
  have p2_88 := phi13_pow_step ι ζ hζ 4084 587 587 3994 44 44 p2_44 p2_44 (by decide +kernel)
  have p2_89 := phi13_pow_step ι ζ hζ 4084 3994 4084 2992 88 1 p2_88 p2_1 (by decide +kernel)
  have p3_1 : (V 4085)^1=V 4085 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 4085 4085 4085 2116 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 4085 2116 2116 3567 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_5 := phi13_pow_step ι ζ hζ 4085 3567 4085 594 4 1 p3_4 p3_1 (by decide +kernel)
  have p3_10 := phi13_pow_step ι ζ hζ 4085 594 594 3803 5 5 p3_5 p3_5 (by decide +kernel)
  have p3_11 := phi13_pow_step ι ζ hζ 4085 3803 4085 1023 10 1 p3_10 p3_1 (by decide +kernel)
  have p3_22 := phi13_pow_step ι ζ hζ 4085 1023 1023 2688 11 11 p3_11 p3_11 (by decide +kernel)
  have p3_44 := phi13_pow_step ι ζ hζ 4085 2688 2688 546 22 22 p3_22 p3_22 (by decide +kernel)
  have p3_88 := phi13_pow_step ι ζ hζ 4085 546 546 1060 44 44 p3_44 p3_44 (by decide +kernel)
  have p3_89 := phi13_pow_step ι ζ hζ 4085 1060 4085 2939 88 1 p3_88 p3_1 (by decide +kernel)
  have p4_1 : (V 3866)^1=V 3866 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3866 3866 3866 1004 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 3866 1004 1004 2949 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_5 := phi13_pow_step ι ζ hζ 3866 2949 3866 768 4 1 p4_4 p4_1 (by decide +kernel)
  have p4_10 := phi13_pow_step ι ζ hζ 3866 768 768 40 5 5 p4_5 p4_5 (by decide +kernel)
  have p4_11 := phi13_pow_step ι ζ hζ 3866 40 3866 1123 10 1 p4_10 p4_1 (by decide +kernel)
  have p4_22 := phi13_pow_step ι ζ hζ 3866 1123 1123 2938 11 11 p4_11 p4_11 (by decide +kernel)
  have p4_44 := phi13_pow_step ι ζ hζ 3866 2938 2938 2195 22 22 p4_22 p4_22 (by decide +kernel)
  have p4_88 := phi13_pow_step ι ζ hζ 3866 2195 2195 775 44 44 p4_44 p4_44 (by decide +kernel)
  have p4_89 := phi13_pow_step ι ζ hζ 3866 775 3866 974 88 1 p4_88 p4_1 (by decide +kernel)
  have p5_1 : (V 3867)^1=V 3867 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3867 3867 3867 1005 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 3867 1005 1005 2948 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_5 := phi13_pow_step ι ζ hζ 3867 2948 3867 1950 4 1 p5_4 p5_1 (by decide +kernel)
  have p5_10 := phi13_pow_step ι ζ hζ 3867 1950 1950 510 5 5 p5_5 p5_5 (by decide +kernel)
  have p5_11 := phi13_pow_step ι ζ hζ 3867 510 3867 1981 10 1 p5_10 p5_1 (by decide +kernel)
  have p5_22 := phi13_pow_step ι ζ hζ 3867 1981 1981 1531 11 11 p5_11 p5_11 (by decide +kernel)
  have p5_44 := phi13_pow_step ι ζ hζ 3867 1531 1531 2608 22 22 p5_22 p5_22 (by decide +kernel)
  have p5_88 := phi13_pow_step ι ζ hζ 3867 2608 2608 1824 44 44 p5_44 p5_44 (by decide +kernel)
  have p5_89 := phi13_pow_step ι ζ hζ 3867 1824 3867 773 88 1 p5_88 p5_1 (by decide +kernel)
  have a0 : V 3834+1=V 3835 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3834 1 3835 (by decide +kernel)
  have d0 : (V 3834+1)^89+(V 3834)^89=V 203 := by
    rw [a0]
    change (phi13WordVal ι ζ 3835)^89+(phi13WordVal ι ζ 3834)^89=phi13WordVal ι ζ 203
    rw [p1_89,p0_89]
    exact phi13_add_words ι ζ 3954 4025 203 (by decide +kernel)
  have d1 : (V 3835+1)^89+(V 3835)^89=V 203 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 4084+1=V 4085 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 4084 1 4085 (by decide +kernel)
  have d2 : (V 4084+1)^89+(V 4084)^89=V 203 := by
    rw [a2]
    change (phi13WordVal ι ζ 4085)^89+(phi13WordVal ι ζ 4084)^89=phi13WordVal ι ζ 203
    rw [p3_89,p2_89]
    exact phi13_add_words ι ζ 2939 2992 203 (by decide +kernel)
  have d3 : (V 4085+1)^89+(V 4085)^89=V 203 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3866+1=V 3867 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3866 1 3867 (by decide +kernel)
  have d4 : (V 3866+1)^89+(V 3866)^89=V 203 := by
    rw [a4]
    change (phi13WordVal ι ζ 3867)^89+(phi13WordVal ι ζ 3866)^89=phi13WordVal ι ζ 203
    rw [p5_89,p4_89]
    exact phi13_add_words ι ζ 773 974 203 (by decide +kernel)
  have d5 : (V 3867+1)^89+(V 3867)^89=V 203 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 3834,V 3835,V 4084,V 4085,V 3866,V 3867]
  have hmem (i : Fin 6) : (f i+1)^89+(f i)^89=V 203 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 3835 3834 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 4084 3834 270 2673 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 4084 3835 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 4085 3834 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 4085 3835 270 2673 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 4085 4084 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3866 3834 480 529 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3866 3835 481 1752 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3866 4084 238 2700 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3866 4085 239 2605 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3867 3834 481 1752 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3867 3835 480 529 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3867 4084 239 2605 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3867 4085 238 2700 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3867 3866 1 1 (by decide +kernel) (by decide +kernel)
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
  exact ⟨V 203,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end MathFleet.W23.A401119
