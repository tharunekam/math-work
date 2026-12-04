import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.JointDensityField
import FleetResearch.W23.A401119.JointDensitySubfields
import Mathlib

namespace MathFleet.W23.A401119

section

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

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_97 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^97+x^97=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 258)^1=V 258 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 258 258 258 12 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 258 12 258 3096 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 258 3096 3096 960 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_12 := phi13_pow_step ι ζ hζ 258 960 960 4053 6 6 p0_6 p0_6 (by decide +kernel)
  have p0_24 := phi13_pow_step ι ζ hζ 258 4053 4053 3140 12 12 p0_12 p0_12 (by decide +kernel)
  have p0_48 := phi13_pow_step ι ζ hζ 258 3140 3140 3439 24 24 p0_24 p0_24 (by decide +kernel)
  have p0_96 := phi13_pow_step ι ζ hζ 258 3439 3439 2338 48 48 p0_48 p0_48 (by decide +kernel)
  have p0_97 := phi13_pow_step ι ζ hζ 258 2338 258 4082 96 1 p0_96 p0_1 (by decide +kernel)
  have p1_1 : (V 259)^1=V 259 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 259 259 259 13 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 259 13 259 3351 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 259 3351 3351 925 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_12 := phi13_pow_step ι ζ hζ 259 925 925 379 6 6 p1_6 p1_6 (by decide +kernel)
  have p1_24 := phi13_pow_step ι ζ hζ 259 379 379 2738 12 12 p1_12 p1_12 (by decide +kernel)
  have p1_48 := phi13_pow_step ι ζ hζ 259 2738 2738 1830 24 24 p1_24 p1_24 (by decide +kernel)
  have p1_96 := phi13_pow_step ι ζ hζ 259 1830 1830 1212 48 48 p1_48 p1_48 (by decide +kernel)
  have p1_97 := phi13_pow_step ι ζ hζ 259 1212 259 3614 96 1 p1_96 p1_1 (by decide +kernel)
  have p2_1 : (V 3074)^1=V 3074 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 3074 3074 3074 644 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 3074 644 3074 2566 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 3074 2566 2566 564 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_12 := phi13_pow_step ι ζ hζ 3074 564 564 1328 6 6 p2_6 p2_6 (by decide +kernel)
  have p2_24 := phi13_pow_step ι ζ hζ 3074 1328 1328 1416 12 12 p2_12 p2_12 (by decide +kernel)
  have p2_48 := phi13_pow_step ι ζ hζ 3074 1416 1416 202 24 24 p2_24 p2_24 (by decide +kernel)
  have p2_96 := phi13_pow_step ι ζ hζ 3074 202 202 4025 48 48 p2_48 p2_48 (by decide +kernel)
  have p2_97 := phi13_pow_step ι ζ hζ 3074 4025 3074 3732 96 1 p2_96 p2_1 (by decide +kernel)
  have p3_1 : (V 3075)^1=V 3075 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 3075 3075 3075 645 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 3075 645 3075 1153 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 3075 1153 1153 131 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_12 := phi13_pow_step ι ζ hζ 3075 131 131 7 6 6 p3_6 p3_6 (by decide +kernel)
  have p3_24 := phi13_pow_step ι ζ hζ 3075 7 7 21 12 12 p3_12 p3_12 (by decide +kernel)
  have p3_48 := phi13_pow_step ι ζ hζ 3075 21 21 273 24 24 p3_24 p3_24 (by decide +kernel)
  have p3_96 := phi13_pow_step ι ζ hζ 3075 273 273 265 48 48 p3_48 p3_48 (by decide +kernel)
  have p3_97 := phi13_pow_step ι ζ hζ 3075 265 3075 3960 96 1 p3_96 p3_1 (by decide +kernel)
  have p4_1 : (V 978)^1=V 978 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 978 978 978 3793 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 978 3793 978 55 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 978 55 55 1301 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_12 := phi13_pow_step ι ζ hζ 978 1301 1301 409 6 6 p4_6 p4_6 (by decide +kernel)
  have p4_24 := phi13_pow_step ι ζ hζ 978 409 409 331 12 12 p4_12 p4_12 (by decide +kernel)
  have p4_48 := phi13_pow_step ι ζ hζ 978 331 331 4018 24 24 p4_24 p4_24 (by decide +kernel)
  have p4_96 := phi13_pow_step ι ζ hζ 978 4018 4018 1966 48 48 p4_48 p4_48 (by decide +kernel)
  have p4_97 := phi13_pow_step ι ζ hζ 978 1966 978 1174 96 1 p4_96 p4_1 (by decide +kernel)
  have p5_1 : (V 979)^1=V 979 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 979 979 979 3792 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 979 3792 979 3381 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 979 3381 3381 1945 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_12 := phi13_pow_step ι ζ hζ 979 1945 1945 491 6 6 p5_6 p5_6 (by decide +kernel)
  have p5_24 := phi13_pow_step ι ζ hζ 979 491 491 2992 12 12 p5_12 p5_12 (by decide +kernel)
  have p5_48 := phi13_pow_step ι ζ hζ 979 2992 2992 1834 24 24 p5_24 p5_24 (by decide +kernel)
  have p5_96 := phi13_pow_step ι ζ hζ 979 1834 1834 1260 48 48 p5_48 p5_48 (by decide +kernel)
  have p5_97 := phi13_pow_step ι ζ hζ 979 1260 979 1402 96 1 p5_96 p5_1 (by decide +kernel)
  have a0 : V 258+1=V 259 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 258 1 259 (by decide +kernel)
  have d0 : (V 258+1)^97+(V 258)^97=V 492 := by
    rw [a0]
    change (phi13WordVal ι ζ 259)^97+(phi13WordVal ι ζ 258)^97=phi13WordVal ι ζ 492
    rw [p1_97,p0_97]
    exact phi13_add_words ι ζ 3614 4082 492 (by decide +kernel)
  have d1 : (V 259+1)^97+(V 259)^97=V 492 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 3074+1=V 3075 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3074 1 3075 (by decide +kernel)
  have d2 : (V 3074+1)^97+(V 3074)^97=V 492 := by
    rw [a2]
    change (phi13WordVal ι ζ 3075)^97+(phi13WordVal ι ζ 3074)^97=phi13WordVal ι ζ 492
    rw [p3_97,p2_97]
    exact phi13_add_words ι ζ 3960 3732 492 (by decide +kernel)
  have d3 : (V 3075+1)^97+(V 3075)^97=V 492 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 978+1=V 979 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 978 1 979 (by decide +kernel)
  have d4 : (V 978+1)^97+(V 978)^97=V 492 := by
    rw [a4]
    change (phi13WordVal ι ζ 979)^97+(phi13WordVal ι ζ 978)^97=phi13WordVal ι ζ 492
    rw [p5_97,p4_97]
    exact phi13_add_words ι ζ 1402 1174 492 (by decide +kernel)
  have d5 : (V 979+1)^97+(V 979)^97=V 492 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 258,V 259,V 3074,V 3075,V 978,V 979]
  have hmem (i : Fin 6) : (f i+1)^97+(f i)^97=V 492 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 259 258 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 3074 258 3328 3738 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 3074 259 3329 1343 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 3075 258 3329 1343 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 3075 259 3328 3738 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 3075 3074 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 978 258 720 3085 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 978 259 721 3805 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 978 3074 4048 4041 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 978 3075 4049 2951 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 979 258 721 3805 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 979 259 720 3085 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 979 3074 4049 2951 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 979 3075 4048 4041 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 979 978 1 1 (by decide +kernel) (by decide +kernel)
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
  exact ⟨V 492,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

open OMA.S_oeis_a401119

def twelveClassReps : List ℕ := [41, 59, 89, 97, 101, 157, 187, 209, 251, 283, 307, 341, 367, 397, 461, 479, 671]

theorem twelve_residual_exclusions : ∀ r ∈ twelveClassReps, 4 < diffUnif 12 r := by
  let K := GaloisField 2 12
  let ι := algebraMap (ZMod 2) K
  obtain ⟨ζ,hζ⟩ := exists_phi13_root
  have hdesc {d : ℕ} (h : ∃ x : K, x^16 ≠ x ∧ ((x+1)^d+x^d)^16=(x+1)^d+x^d) :
      4 < diffUnif 12 d := by
    obtain ⟨x,hx,ho⟩ := h
    exact diffUnif_gt_four_of_odd_descent_witness (e:=4) (m:=3) (by decide) (by decide)
      (by decide) _ x ho rfl hx
  have hsix {d : ℕ} (h : ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^d+x^d=b})) :
      4 < diffUnif 12 d := by
    obtain ⟨b,⟨f⟩⟩ := h
    have hm : ∀ i ∈ (Set.univ : Set (Fin 6)), (f i).val ∈ differenceFiber d (1:K) b :=
      fun i _ => (f i).property
    have hi : Function.Injective (fun i => (f i).val) := Subtype.val_injective.comp f.injective
    have hc := Set.ncard_le_ncard_of_injOn _ hm hi.injOn
    have hlo : 6 ≤ (differenceFiber d (1:K) b).ncard := by simpa using hc
    have hdu := ncard_differenceFiber_le_diffUnif 12 d 1 b one_ne_zero
    omega
  intro r hr
  simp only [twelveClassReps,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdesc (odd_twelfth_certificate_41 ι hζ)
  · exact hsix (phi13_six_59 ι ζ hζ)
  · exact hsix (phi13_six_89 ι ζ hζ)
  · exact hsix (phi13_six_97 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_101 ι hζ)
  · exact hdesc (odd_twelfth_certificate_157 ι hζ)
  · exact hdesc (odd_twelfth_certificate_187 ι hζ)
  · exact hsix (phi13_six_209 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_251 ι hζ)
  · exact hdesc (odd_twelfth_certificate_283 ι hζ)
  · exact hsix (phi13_six_307 ι ζ hζ)
  · exact hsix (phi13_six_341 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_367 ι hζ)
  · exact hdesc (odd_twelfth_certificate_397 ι hζ)
  · exact hsix (phi13_six_461 ι ζ hζ)
  · exact hsix (phi13_six_479 ι ζ hζ)
  · exact hdesc (odd_twelfth_certificate_671 ι hζ)

def twelveCodeWords : List ℕ := [
  1809258296079412344106219713829877779620847892857050250063801125845680128256,
  8861847575716419609587286877400039595850412575730613738143098123355291651,
  10601109348716622118380405212039391840151819381785624680681103348427915265,
  452313010345006485854787787646537477413013268247650197959845169917933406720,
  5976912336320659698987711222372850353155816144462689264598092863896551426,
  904625897470511542896622387190033008561262569693496250533987787660851150848,
  43874346312577251048352061185801326574616413851246497811057816650124844794624,
  3540609987750686749329203754206245190957372336500670718810545738202873856,
  96255436191999984490119761443797770351969727820950757719176644658435,
  1356952376243323134602054245088959690801417551925766152014982910742750036480,
  41410795663129222882714609020206229390087625244912062935174482774458368,
  3171490481382512188389615578181775237577083468824462548391473712887379265282,
  1267117502997732855960557360822772998206666041781912863291869526818816,
  151948847781565635828399404027964503195324379603058548875028445402578485248,
  98607734685281634587544358268955801334286605667627060666313702158989524992256,
  483203124938093380270351646935609713157241889805544076218616708923195392,
  8848038870475795859066061056056940205685270530585622911103760009051635713,
  315940095172941616282698821583316714881557960861217069455198126086,
  99961139590821771592631655814749555206682311880435120563586309747503215612928,
  1766847066012525326319447988257490920276234449869324239746682727459454983,
  104031955363081520616919049031625366445509957688868799291336848456695303635712,
  84130196738236779481791621905976916417094700151257537576366746705226039951616,
  324727167828054157098769141016603748095521872213056690478183656233927704579,
  7067415219420158591078934578735555114137182639142813297888989050828751361,
  452347465235005356964229312490557056231840765632004552879375419628301846016,
  41410583393336425725628044339549984493274647467810786577023634153603072,
  906392544863192958332065727372682312729345916337373386584444880737559117824,
  23050754400413919911426486803528431010994038216686038228789333622980608,
  3533694214711629549578870836796272710166494076050115016946265549109854208,
  386939588066307776568705795665460258806149365603370911922021635899841865475,
  1356952349327236231121420523807108882674481238874221582497064151694629143040,
  27607330531749430377065147573754068694523380213108451766118786185297925,
  5300595219695572294277534016244865592943217172382271501825594218862608386,
  904625858927453335820655221793399499200782729576165304740341277314286419968,
  20705239451779314348346245397762158703130981651827813328118767241134087,
  30757273726304257118125933815189614502981739838710713127226435823887437529344,
  386497796244630789375901486391422621853110187384680897433803738536291584,
  392253851873494926030357851607650867884199180513196403493095194969501859841,
  452316731131526546947950612387190690175830209288888336568106979503646967044,
  2713911654151600033998033856411729980198015420216723788531124191926048261632,
  527795599339566835155188288735752010735965208175171198733053394944,
  3574331612046671523855769855453782671208329303108896200180585827591729971243,
  6901746351611427056102417325572405016455649742784826500010534408159232,
  330400401851566663737758242747841091441363888833525665370595601096602812419,
  1501820032021584614694058063563520246722361696773198525408484641763009495553,
  452317809296962500377204766963272466597383273124479370688683939111299449856,
  5328148285035316224953666668862678210736664608266387059135130471198031874,
  135221286226271996140084331144322007434037791919503483747867801157638,
  64680737509167184919346682832354958943291020825160670791716903775229211771648,
  3540595878371847493484659516013747335658861486280079245890341067963760640,
  82775461251486428771864788132678897341060417771630533839466956604416,
  1356952349245507362018768777781811209209638316144898348325755874118820102656,
  1021458775261884723313643732601447532057542171947886736919654646232907776,
  2266864838136242316576058252336588254106013200561624842083961184396387550466,
  904625805007592140304780558248156517862136597018211960145918889046243803136,
  20705450076886568710917625954322423248208563662087906602353213521199104,
  3169723634844300083206414336796998509833865406577326919838134625154776432896,
  48393104269142459075633555386397237294290680609672680445657519978119168,
  210254800771979660824398781280033402624919735964423600932081979305283289089,
  452318779771536381667271485195842627916085731327207506055084272509939381047,
  1810031345590146221583395497287891676421992144368391451996848415191578379264,
  1766860335361262985782647511803832244746091067987215999765697675430789125,
  10601217399029085031038222630254991999363869878577346048190822567701905414,
  11760134063166982978452215416004690412638620495817657314816863813044000653568,
  12788935981425667074858114296153699791807665810572271181284937218280914947,
  1356938572709745851102109417738004986625456033156742576259405017415233307136,
  453147959894110893443579080054505698643274137845276965459072769566783328256,
  6301294414619828751199867232200425923459668204202354677577133522797395970,
  906395497714792936663746776407250731789301967250136509484435716435165052932,
  2713897796739050082802983800041825475767937455900831960976313063052352160512,
  6902274554688801093004210833790094663206814866182687904791879712112640,
  121912448101583875711324718975410037223531079498539869369730989530848167683,
  13830452649889906671780668154411994574393355409410962476444021706063872,
  339385314947500621301107691233724817854510318483597281919298961427,
  83683177583018521584921309678241736150655306853941045903685181391142700211202,
  6012069340903035185043946962000876661592800894419459343693703721058304,
  8854940773969263429105485867217093198131412656482883737637856191317409797,
  3533694550811666327375530804066350132652403952349387025052987024170024960,
  80879841611273354090820588964585190811814465241917718693382950692608,
  12381732948610547200025056005254146968102668862888647062420522864297902081,
  452313037302893064705384860291077344106413199000222716430600674097806442496,
  30306437828797406693343320140695651219237370617518053822215982138768226483968,
  1766868021924438951186858582767678907823516629951258731594501747585843244,
  2268637886093696841470556848760117126621605052777472055556318544228020912900,
  2713877091570359847067929465765409556684709469012757126443750438244783751424,
  41411005464954004172267479121056041000831603235196817062169245014491136,
  1356938545749807218641690918665320367695757291976313468732129854570725638657,
  53380694404172143265087568133838903161511590135987132684062808598380544,
  5300541299647444730867614912062814666334446319016841844265947833905119234,
  906394781906884547133540290900462064820854711042585203421592743920239902787,
  1809278596919664084800106604780402448530732039702038066066069031710607344384,
  3540608724004304050752151585623339265183589158358898145862757180600614912,
  10601163689761081064104922084054331698943499219765465948441767873884454915,
  1356938572711809143907223105695029748123408593339571008156847950425970114560,
  862718295817083586512893317247359284173786663268669629961291759259484167,
  15830949700519635922397992858824148558811761730745175073821901542608619985408,
  904625697167836003500542368818474144892712315917198667690735695863717363712,
  254425977538711973066214586248736356317272312647977567076050173646638153807,
  2265097957265853531702995799894880499412974187278799570649482950332590850304,
  34589612398319078105163112401672930453213936130316814686106721961641472,
  13803494339091054760824892529606185509998336658164591190275014667862016,
  315940095160770324594114585511800467664681372177947430641071032155,
  48366144320868321734543933365181544177741828711006586036822987312922624,
  1766847803198554451996314141637631367966015734717071289530793895911292966,
  30228992200721965533052105791933559778240121754352233534004884415001185485568,
  1809258296140707388866434638900150381671113215084758684089395917311170445568,
  8861842310101836181728213590291737643935578199985361555593222505776939011,
  10601109348811431462991685642578110681717827618509963141703341024479281153,
  452312848585326482947596685648802823417570342302892364206513697856558217472,
  6218473458458329431547927677775553705281507160398406919982465641980362754,
  904625899471445084599208934453396931831725928463105783497129712700203466752,
  15378657557070508952524001398087132323941239746906480216271226543919215608576,
  6911645702251396914998143707395830808488822487299018161149006965768192,
  7067493044845354471449802654093360238386542614718846979634060437005272323,
  13830549850362814764966927146469426459002009854262212246308616832811520,
  41410795663129222862136666011188606698840592942528762295032091066236928,
  3171490481382520223088074036665307099845701614401572914138647642281609266946,
  3235193609699729561069187198848689000485609704742574948425143024680960,
  233223812761782691128561387649679362182092113932765190292535335742086578232,
  14929857697377353793032480178733548749109589828457755630039854067843250257920,
  1559875555037421336378126983177318634359494667078063744139199734203352064,
  8848038863482401490451309521317477888305134595141215418183757540014161921,
  135115673430912060786836068902803278137730046103173906675106238693382,
  14474011208584424190085553722159808728677703292770363086108693341726652467968,
  1766847066012525301850229059590535656131813995763097696472139173826920455,
  14021698495011509330627541153778125607861725270847359581273704451493326750464,
  13569392359247222895553052916307727969970031014767207887916798479448408195328,
  47884318997464807294824388093192782616727632971327752522239210497484521475]

def twelveReductionCode (d : ℕ) : ℕ :=
  ((twelveCodeWords.getD (d / 32) 0) / 256^(d%32)) % 256

def twelveReducedIntegerTest (d : ℕ) : Prop :=
  let c := twelveReductionCode d
  if c = 0 then d.gcd 4095 ≠ 1
  else if c < 4 then d%7 = 2^(c-1)
  else if c < 8 then d%15 = 2^(c-4)
  else if c < 14 then d%63 = 2^(c-8)
  else if c < 38 then orbit 12 d ∈ twelvePositiveOrbits
  else
    let k := (c-38)/12
    let j := (c-38)%12
    let r := twelveClassReps.getD k 0
    k < twelveClassReps.length ∧
      (d = (2^j*r)%4095 ∨ (d*r)%4095 = 2^j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem twelve_reduction_table : ∀ d : Fin 4095, twelveReducedIntegerTest d.val := by
  unfold twelveReducedIntegerTest
  decide +kernel

theorem twelve_reduced_unit_cover (d : ℕ) (hd : d < 4095) (hu : d.gcd 4095 = 1) :
    (∃ j < 3, d%7 = 2^j) ∨ (∃ j < 4, d%15 = 2^j) ∨ (∃ j < 6, d%63 = 2^j) ∨
    orbit 12 d ∈ twelvePositiveOrbits ∨
    ∃ r ∈ twelveClassReps, ∃ j < 12, d = (2^j*r)%4095 ∨ (d*r)%4095=2^j := by
  obtain h := twelve_reduction_table ⟨d,hd⟩
  change twelveReducedIntegerTest d at h
  let c := twelveReductionCode d
  change (if c=0 then _ else _) at h
  split at h
  next => exact (h hu).elim
  next h0 =>
    split at h
    next h4 => exact Or.inl ⟨c-1, by change c < 4 at h4; omega, h⟩
    next hc4 =>
      split at h
      next h8 => exact Or.inr (Or.inl ⟨c-4, by change c < 8 at h8; omega, h⟩)
      next hc8 =>
        split at h
        next h14 => exact Or.inr (Or.inr (Or.inl ⟨c-8, by change c < 14 at h14; omega, h⟩))
        next hc14 =>
          split at h
          next h38 => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          next hc38 =>
            obtain ⟨hk,hr⟩ := h
            let k := (c-38)/12
            let j := (c-38)%12
            have hkr : twelveClassReps.getD k 0 ∈ twelveClassReps := by
              rw [List.getD_eq_getElem _ _ hk]
              exact List.getElem_mem _
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,hkr,j,Nat.mod_lt _ (by decide),hr⟩)))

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

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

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

theorem diffUnif_eq_of_power_inverse (n d e : ℕ)
    (hinv : ∀ x : GaloisField 2 n, (x ^ d) ^ e = x)
    (hrev : ∀ x : GaloisField 2 n, (x ^ e) ^ d = x) :
    OMA.S_oeis_a401119.diffUnif n d = OMA.S_oeis_a401119.diffUnif n e :=
  le_antisymm (diffUnif_le_of_power_inverse n d e hinv hrev)
    (diffUnif_le_of_power_inverse n e d hrev hinv)

theorem power_comp_mod_inverse (n d e : ℕ) (hn : n ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hde : (d * e) % (2 ^ n - 1) = 1)
    (x : GaloisField 2 n) :
    (x ^ d) ^ e = x := by
  calc
    (x ^ d) ^ e = x ^ (d * e) := (pow_mul x d e).symm
    _ = x ^ ((d * e) % (2 ^ n - 1)) :=
      galoisField_pow_mod n (d * e) hn (Nat.mul_ne_zero hd he) (by omega) x
    _ = x := by rw [hde, pow_one]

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

theorem twelve_symmetry_preserves_du {d r j : ℕ} (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < 12)
    (h : d = (2^j*r)%4095 ∨ (d*r)%4095 = 2^j) : diffUnif 12 d = diffUnif 12 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 12 r j (by decide) hr hd
  · have hs : j + (12-j) = 12 := by omega
    have hp : (d*(2^(12-j)*r))%4095 = 1 := by
      calc
        (d*(2^(12-j)*r))%4095 = ((d*r)*2^(12-j))%4095 := by ac_rfl
        _ = (((d*r)%4095)*2^(12-j))%4095 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ←pow_add, hs]; decide
    exact (diffUnif_eq_of_mod_inverse 12 d (2^(12-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hp).trans
        (diffUnif_frobenius 12 r (12-j))

theorem twelve_unit_orbit_of_residual_exclusions
    (hex : ∀ r ∈ twelveClassReps, 4 < diffUnif 12 r) {d : ℕ}
    (hd : d ∈ Finset.Icc 1 4094) (hu : d.gcd 4095=1) (hf : diffUnif 12 d=4) :
    orbit 12 d ∈ twelvePositiveOrbits := by
  have hh := Finset.mem_Icc.mp hd
  have hd0 : d ≠ 0 := by omega
  obtain h | h | h | h | h := twelve_reduced_unit_cover d (by omega) hu
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=3) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=4) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=6) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · exact h
  · obtain ⟨r,hr,j,hj,he⟩ := h
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact (by decide : 0 ∉ twelveClassReps) hr
    have hb := hex r hr
    rw [← twelve_symmetry_preserves_du hd0 hr0 hj he,hf] at hb
    omega

theorem admissible_reduction_at_twelve {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)) :
    orbit 12 (d%4095) ∈ twelvePositiveOrbits := by
  have h := even_subfield_admissible_residue (t:=12) (by decide) hn (by decide) h12 hd
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp h
  exact twelve_unit_orbit_of_residual_exclusions twelve_residual_exclusions hr hc hf

def twelveAllowedResidues : Finset ℕ :=
  ([73, 146, 292, 521, 577, 584, 731, 1042, 1154, 1168, 1462, 1627, 1739, 1753, 2047, 2084, 2308, 2336, 2413, 2861, 2917, 2924, 3071, 3254, 3478, 3506, 3583, 3839, 3967, 4031, 4063, 4079, 4087, 4091, 4093, 4094] : List ℕ).toFinset

theorem twelve_allowed_residues_as_orbits :
    twelveAllowedResidues = (orbit 12 73 ∪ orbit 12 731) ∪ orbit 12 2047 := by
  decide +kernel

theorem admissible_mod4095_mem_explicit {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)) :
    d % 4095 ∈ twelveAllowedResidues := by
  have ho := admissible_reduction_at_twelve hn h12 hd
  have hself : d % 4095 ∈ orbit 12 (d % 4095) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by decide), ?_⟩
    change (2 ^ (0 : ℕ) * (d % 4095)) % 4095 = d % 4095
    simp
  rw [twelve_allowed_residues_as_orbits]
  simp only [twelvePositiveOrbits, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with h | h | h
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hself)))
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hself)))
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inr hself)

def crt24TwelveResidues : Finset ℕ :=
  (orbit 12 73 ∪ orbit 12 731) ∪ orbit 12 2047

def crt24Residues : Finset ℕ :=
  crt24TwelveResidues.biUnion (fun r =>
    ((Finset.range 17).filter (fun j => (r + 4095 * j) % 255 ∈ orbit 8 254)).image
      (fun j => r + 4095 * j))

theorem crt24_recombine (d : ℕ) (h12 : d % 4095 ∈ crt24TwelveResidues)
    (h8 : d % 255 ∈ orbit 8 254) : d % 69615 ∈ crt24Residues := by
  let r := d % 4095
  let j := d / 4095 % 17
  have hrepr : d % 69615 = r + 4095 * j := Nat.mod_mul (a := 4095) (b := 17) (x := d)
  have hj : j ∈ Finset.range 17 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hm : (r + 4095 * j) % 255 = d % 255 := by
    rw [← hrepr]
    exact Nat.mod_mod_of_dvd _ (by decide : 255 ∣ 69615)
  apply Finset.mem_biUnion.mpr
  refine ⟨r, h12, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, hrepr.symm⟩⟩
  rwa [hm]

def eightResidual (i : Fin 4) : ℕ := ![7,11,13,43] i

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

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem eight_unit_cover : ∀ d : Fin 255, d.val.gcd 255=1 →
    (∃ j : Fin 4, d.val%15=2^j.val) ∨ orbit 8 d.val = orbit 8 254 ∨
    ∃ i : Fin 4, ∃ j : Fin 8,
      d.val=(2^j.val*eightResidual i)%255 ∨ (d.val*eightResidual i)%255=2^j.val := by
  decide +kernel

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

theorem eight_upper_of_four_witnesses (h7 : 4 < diffUnif 8 7) (h11 : 4 < diffUnif 8 11)
    (h13 : 4 < diffUnif 8 13) (h43 : 4 < diffUnif 8 43) : a 8 ≤ 1 := by
  classical
  let S := ((Finset.Icc 1 (2^8-2)).filter
    (fun d => Nat.gcd d (2^8-1)=1 ∧ diffUnif 8 d=4)).image (orbit 8)
  have hs : S ⊆ {orbit 8 254} := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_singleton.mpr (eight_orbit_of_four_witnesses h7 h11 h13 h43 hr hc hf)
  change S.card ≤ 1
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

end

section

variable {K : Type*} [Field K]

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem add_one_ne_zero_of_ne_one {x : K} (hx : x ≠ 1) :
    x + 1 ≠ 0 := by
  intro h
  exact hx (CharTwo.add_eq_zero.mp h)

theorem inverse_derivative_eq {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x + 1)⁻¹ + x⁻¹ = (x * (x + 1))⁻¹ := by
  have hxplus : x + 1 ≠ 0 := add_one_ne_zero_of_ne_one hx1
  have hp : x * (x + 1) ≠ 0 := mul_ne_zero hx0 hxplus
  have hmul : ((x + 1)⁻¹ + x⁻¹) * (x * (x + 1)) = 1 := by
    calc
      _ = ((x + 1)⁻¹ * (x + 1)) * x + (x⁻¹ * x) * (x + 1) := by ring
      _ = x + (x + 1) := by rw [inv_mul_cancel₀ hxplus, inv_mul_cancel₀ hx0]; ring
      _ = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  calc
    (x + 1)⁻¹ + x⁻¹ =
        (((x + 1)⁻¹ + x⁻¹) * (x * (x + 1))) * (x * (x + 1))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]
    _ = (x * (x + 1))⁻¹ := by rw [hmul, one_mul]

theorem inverse_derivative_same_pair {x z : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (h : (x + 1)⁻¹ + x⁻¹ = (z + 1)⁻¹ + z⁻¹) :
    x = z ∨ x = z + 1 := by
  rw [inverse_derivative_eq hx0 hx1, inverse_derivative_eq hz0 hz1] at h
  have hprod : x * (x + 1) = z * (z + 1) := by
    have hi := congrArg (fun y : K => y⁻¹) h
    simpa only [inv_inv] using hi
  have hfactor : (x - z) * (x + z + 1) = 0 := by
    calc
      _ = x * (x + 1) - z * (z + 1) := by ring
      _ = 0 := sub_eq_zero.mpr hprod
  rcases mul_eq_zero.mp hfactor with hleft | hright
  · exact Or.inl (sub_eq_zero.mp hleft)
  · apply Or.inr
    exact CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using hright)

theorem inverse_fiber_ncard_le (b : K) :
    Set.ncard {x : K | (x + 1)⁻¹ + x⁻¹ = b} ≤ 4 := by
  classical
  by_cases hz : ∃ z : K, z ≠ 0 ∧ z ≠ 1 ∧ (z + 1)⁻¹ + z⁻¹ = b
  · obtain ⟨z, hz0, hz1, hzb⟩ := hz
    have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1, z, z + 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      have hpair := inverse_derivative_same_pair hx0 hx1 hz0 hz1 (hx.trans hzb.symm)
      rcases hpair with rfl | rfl <;> simp
    have h0 := Set.ncard_insert_le (0 : K) ({1, z, z + 1} : Set K)
    have h1 := Set.ncard_insert_le (1 : K) ({z, z + 1} : Set K)
    have h2 := Set.ncard_insert_le z ({z + 1} : Set K)
    simp only [Set.ncard_singleton] at h2
    exact (Set.ncard_le_ncard hsub).trans (by omega)
  · have hsub : {x : K | (x + 1)⁻¹ + x⁻¹ = b} ⊆ ({0, 1} : Set K) := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hx1 : x = 1
      · simp [hx1]
      exact (hz ⟨x, hx0, hx1, hx⟩).elim
    calc
      _ ≤ ({0, 1} : Set K).ncard := Set.ncard_le_ncard hsub
      _ = 2 := Set.ncard_pair zero_ne_one
      _ ≤ 4 := by decide

end

section



theorem inverse_power {n : ℕ} (hn : 2 ≤ n) (x : GaloisField 2 n) :
    x ^ (2 ^ n - 2) = x⁻¹ := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hpos : 2 ^ n - 2 ≠ 0 := by omega
  by_cases hx : x = 0
  · rw [hx, zero_pow hpos, inv_zero]
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using
      (GaloisField.card 2 n (by omega : n ≠ 0))
  have hpow : x ^ (2 ^ n - 1) = 1 := by
    simpa only [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have hsucc : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
  have hmul : x ^ (2 ^ n - 2) * x = 1 := by
    rw [← pow_succ, hsucc]
    exact hpow
  calc
    x ^ (2 ^ n - 2) = (x ^ (2 ^ n - 2) * x) * x⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    _ = x⁻¹ := by rw [hmul, one_mul]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem inverse_power_fiber_ncard_le {n : ℕ} (hn : 2 ≤ n) (b : GaloisField 2 n) :
    Set.ncard {x : GaloisField 2 n | (x + 1) ^ (2 ^ n - 2) + x ^ (2 ^ n - 2) = b} ≤ 4 := by
  simp_rw [inverse_power hn]
  exact inverse_fiber_ncard_le b

end

section



theorem three_dvd_mersenne_of_even {n : ℕ} (hn : Even n) :
    3 ∣ 2 ^ n - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
  norm_num [hmod] at h
  exact h

end

end MathFleet.W23.A401119
