import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Joint120CertificatesA
import Mathlib

/-! Joint degree-20 and degree-24 pointwise projection for A401119. Degree-24 rows were recorded by the earlier w10 computation. Numerical counts were previously tabulated by Sajid Khan Hussain and Sean A. Irvine. Each arithmetic certificate here is pure; each dependency is an ordinary Lean declaration. -/

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem joint24_three_segment_packet_2 :
    ((archived24Failures.drop 94).take 30).all archived24RowCheck = true ∧
    ((archived24Failures.drop 124).take 31).all archived24RowCheck = true ∧
    ((archived24Failures.drop 155).take 30).all archived24RowCheck = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem joint20_last_six_groups : (twentyLogGroups.drop 6).all (fun g => g.all twentyLogRowCheck)=true := by
  decide +kernel

end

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

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_209 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^209+x^209=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 260)^1=V 260 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 260 260 260 24 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 260 24 260 1951 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 260 1951 1951 511 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_12 := phi13_pow_step ι ζ hζ 260 511 511 2720 6 6 p0_6 p0_6 (by decide +kernel)
  have p0_13 := phi13_pow_step ι ζ hζ 260 2720 260 2772 12 1 p0_12 p0_1 (by decide +kernel)
  have p0_26 := phi13_pow_step ι ζ hζ 260 2772 2772 3277 13 13 p0_13 p0_13 (by decide +kernel)
  have p0_52 := phi13_pow_step ι ζ hζ 260 3277 3277 3372 26 26 p0_26 p0_26 (by decide +kernel)
  have p0_104 := phi13_pow_step ι ζ hζ 260 3372 3372 1752 52 52 p0_52 p0_52 (by decide +kernel)
  have p0_208 := phi13_pow_step ι ζ hζ 260 1752 1752 3613 104 104 p0_104 p0_104 (by decide +kernel)
  have p0_209 := phi13_pow_step ι ζ hζ 260 3613 260 1285 208 1 p0_208 p0_1 (by decide +kernel)
  have p1_1 : (V 261)^1=V 261 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 261 261 261 25 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 261 25 261 1666 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 261 1666 1666 166 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_12 := phi13_pow_step ι ζ hζ 261 166 166 1046 6 6 p1_6 p1_6 (by decide +kernel)
  have p1_13 := phi13_pow_step ι ζ hζ 261 1046 261 622 12 1 p1_12 p1_1 (by decide +kernel)
  have p1_26 := phi13_pow_step ι ζ hζ 261 622 622 2955 13 13 p1_13 p1_13 (by decide +kernel)
  have p1_52 := phi13_pow_step ι ζ hζ 261 2955 2955 623 26 26 p1_26 p1_26 (by decide +kernel)
  have p1_104 := phi13_pow_step ι ζ hζ 261 623 623 2954 52 52 p1_52 p1_52 (by decide +kernel)
  have p1_208 := phi13_pow_step ι ζ hζ 261 2954 2954 622 104 104 p1_104 p1_104 (by decide +kernel)
  have p1_209 := phi13_pow_step ι ζ hζ 261 622 261 1477 208 1 p1_208 p1_1 (by decide +kernel)
  have p2_1 : (V 2080)^1=V 2080 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 2080 2080 2080 1536 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 2080 1536 2080 390 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 2080 390 390 30 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_12 := phi13_pow_step ι ζ hζ 2080 30 30 340 6 6 p2_6 p2_6 (by decide +kernel)
  have p2_13 := phi13_pow_step ι ζ hζ 2080 340 2080 2772 12 1 p2_12 p2_1 (by decide +kernel)
  have p2_26 := phi13_pow_step ι ζ hζ 2080 2772 2772 3277 13 13 p2_13 p2_13 (by decide +kernel)
  have p2_52 := phi13_pow_step ι ζ hζ 2080 3277 3277 3372 26 26 p2_26 p2_26 (by decide +kernel)
  have p2_104 := phi13_pow_step ι ζ hζ 2080 3372 3372 1752 52 52 p2_52 p2_52 (by decide +kernel)
  have p2_208 := phi13_pow_step ι ζ hζ 2080 1752 1752 3613 104 104 p2_104 p2_104 (by decide +kernel)
  have p2_209 := phi13_pow_step ι ζ hζ 2080 3613 2080 2089 208 1 p2_208 p2_1 (by decide +kernel)
  have p3_1 : (V 2081)^1=V 2081 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 2081 2081 2081 1537 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 2081 1537 2081 4007 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 2081 4007 4007 1727 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_12 := phi13_pow_step ι ζ hζ 2081 1727 1727 1527 6 6 p3_6 p3_6 (by decide +kernel)
  have p3_13 := phi13_pow_step ι ζ hζ 2081 1527 2081 623 12 1 p3_12 p3_1 (by decide +kernel)
  have p3_26 := phi13_pow_step ι ζ hζ 2081 623 623 2954 13 13 p3_13 p3_13 (by decide +kernel)
  have p3_52 := phi13_pow_step ι ζ hζ 2081 2954 2954 622 26 26 p3_26 p3_26 (by decide +kernel)
  have p3_104 := phi13_pow_step ι ζ hζ 2081 622 622 2955 52 52 p3_52 p3_52 (by decide +kernel)
  have p3_208 := phi13_pow_step ι ζ hζ 2081 2955 2955 623 104 104 p3_104 p3_104 (by decide +kernel)
  have p3_209 := phi13_pow_step ι ζ hζ 2081 623 2081 2281 208 1 p3_208 p3_1 (by decide +kernel)
  have p4_1 : (V 3250)^1=V 3250 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3250 3250 3250 1926 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 3250 1926 3250 3495 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 3250 3495 3495 1695 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_12 := phi13_pow_step ι ζ hζ 3250 1695 1695 503 6 6 p4_6 p4_6 (by decide +kernel)
  have p4_13 := phi13_pow_step ι ζ hζ 3250 503 3250 580 12 1 p4_12 p4_1 (by decide +kernel)
  have p4_26 := phi13_pow_step ι ζ hζ 3250 580 580 4047 13 13 p4_13 p4_13 (by decide +kernel)
  have p4_52 := phi13_pow_step ι ζ hζ 3250 4047 4047 3328 26 26 p4_26 p4_26 (by decide +kernel)
  have p4_104 := phi13_pow_step ι ζ hζ 3250 3328 3328 648 52 52 p4_52 p4_52 (by decide +kernel)
  have p4_208 := phi13_pow_step ι ζ hζ 3250 648 648 98 104 104 p4_104 p4_104 (by decide +kernel)
  have p4_209 := phi13_pow_step ι ζ hζ 3250 98 3250 945 208 1 p4_208 p4_1 (by decide +kernel)
  have p5_1 : (V 3251)^1=V 3251 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3251 3251 3251 1927 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 3251 1927 3251 1682 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 3251 1682 1682 422 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_12 := phi13_pow_step ι ζ hζ 3251 422 422 1054 6 6 p5_6 p5_6 (by decide +kernel)
  have p5_13 := phi13_pow_step ι ζ hζ 3251 1054 3251 2192 12 1 p5_12 p5_1 (by decide +kernel)
  have p5_26 := phi13_pow_step ι ζ hζ 3251 2192 2192 770 13 13 p5_13 p5_13 (by decide +kernel)
  have p5_52 := phi13_pow_step ι ζ hζ 3251 770 770 44 26 26 p5_26 p5_26 (by decide +kernel)
  have p5_104 := phi13_pow_step ι ζ hζ 3251 44 44 1104 52 52 p5_52 p5_52 (by decide +kernel)
  have p5_208 := phi13_pow_step ι ζ hζ 3251 1104 1104 3711 104 104 p5_104 p5_104 (by decide +kernel)
  have p5_209 := phi13_pow_step ι ζ hζ 3251 3711 3251 881 208 1 p5_208 p5_1 (by decide +kernel)
  have a0 : V 260+1=V 261 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 260 1 261 (by decide +kernel)
  have d0 : (V 260+1)^209+(V 260)^209=V 192 := by
    rw [a0]
    change (phi13WordVal ι ζ 261)^209+(phi13WordVal ι ζ 260)^209=phi13WordVal ι ζ 192
    rw [p1_209,p0_209]
    exact phi13_add_words ι ζ 1477 1285 192 (by decide +kernel)
  have d1 : (V 261+1)^209+(V 261)^209=V 192 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 2080+1=V 2081 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2080 1 2081 (by decide +kernel)
  have d2 : (V 2080+1)^209+(V 2080)^209=V 192 := by
    rw [a2]
    change (phi13WordVal ι ζ 2081)^209+(phi13WordVal ι ζ 2080)^209=phi13WordVal ι ζ 192
    rw [p3_209,p2_209]
    exact phi13_add_words ι ζ 2281 2089 192 (by decide +kernel)
  have d3 : (V 2081+1)^209+(V 2081)^209=V 192 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3250+1=V 3251 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3250 1 3251 (by decide +kernel)
  have d4 : (V 3250+1)^209+(V 3250)^209=V 192 := by
    rw [a4]
    change (phi13WordVal ι ζ 3251)^209+(phi13WordVal ι ζ 3250)^209=phi13WordVal ι ζ 192
    rw [p5_209,p4_209]
    exact phi13_add_words ι ζ 881 945 192 (by decide +kernel)
  have d5 : (V 3251+1)^209+(V 3251)^209=V 192 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 260,V 261,V 2080,V 2081,V 3250,V 3251]
  have hmem (i : Fin 6) : (f i+1)^209+(f i)^209=V 192 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 261 260 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 2080 260 2340 4092 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 2080 261 2341 3277 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 2081 260 2341 3277 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 2081 261 2340 4092 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 2081 2080 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3250 260 3510 2728 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3250 261 3511 2046 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3250 2080 1170 7 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3250 2081 1171 1364 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3251 260 3511 2046 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3251 261 3510 2728 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3251 2080 1171 1364 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3251 2081 1170 7 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3251 3250 1 1 (by decide +kernel) (by decide +kernel)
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
  exact ⟨V 192,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_157 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^157+x^157)^16 = (x+1)^157+x^157 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 3656+1 = V 3657 := by
    rw [← hone]
    exact phi13_add_words ι ζ 3656 1 3657 (by decide +kernel)
  have p3656_1 : (V 3656) ^ 1 = V 3656 := pow_one _
  have p3656_2 : (V 3656) ^ 2 = V 3359 := descent_word_chain ι hζ 3359 p3656_1 p3656_1 (by decide +kernel)
  have p3656_4 : (V 3656) ^ 4 = V 989 := descent_word_chain ι hζ 989 p3656_2 p3656_2 (by decide +kernel)
  have p3656_8 : (V 3656) ^ 8 = V 3716 := descent_word_chain ι hζ 3716 p3656_4 p3656_4 (by decide +kernel)
  have p3656_9 : (V 3656) ^ 9 = V 4007 := descent_word_chain ι hζ 4007 p3656_8 p3656_1 (by decide +kernel)
  have p3656_18 : (V 3656) ^ 18 = V 1727 := descent_word_chain ι hζ 1727 p3656_9 p3656_9 (by decide +kernel)
  have p3656_19 : (V 3656) ^ 19 = V 295 := descent_word_chain ι hζ 295 p3656_18 p3656_1 (by decide +kernel)
  have p3656_38 : (V 3656) ^ 38 = V 1053 := descent_word_chain ι hζ 1053 p3656_19 p3656_19 (by decide +kernel)
  have p3656_39 : (V 3656) ^ 39 = V 100 := descent_word_chain ι hζ 100 p3656_38 p3656_1 (by decide +kernel)
  have p3656_78 : (V 3656) ^ 78 = V 3055 := descent_word_chain ι hζ 3055 p3656_39 p3656_39 (by decide +kernel)
  have p3656_156 : (V 3656) ^ 156 = V 2432 := descent_word_chain ι hζ 2432 p3656_78 p3656_78 (by decide +kernel)
  have p3656_157 : (V 3656) ^ 157 = V 4057 := descent_word_chain ι hζ 4057 p3656_156 p3656_1 (by decide +kernel)
  have p3657_1 : (V 3657) ^ 1 = V 3657 := pow_one _
  have p3657_2 : (V 3657) ^ 2 = V 3358 := descent_word_chain ι hζ 3358 p3657_1 p3657_1 (by decide +kernel)
  have p3657_4 : (V 3657) ^ 4 = V 988 := descent_word_chain ι hζ 988 p3657_2 p3657_2 (by decide +kernel)
  have p3657_8 : (V 3657) ^ 8 = V 3717 := descent_word_chain ι hζ 3717 p3657_4 p3657_4 (by decide +kernel)
  have p3657_9 : (V 3657) ^ 9 = V 3946 := descent_word_chain ι hζ 3946 p3657_8 p3657_1 (by decide +kernel)
  have p3657_18 : (V 3657) ^ 18 = V 2323 := descent_word_chain ι hζ 2323 p3657_9 p3657_9 (by decide +kernel)
  have p3657_19 : (V 3657) ^ 19 = V 2899 := descent_word_chain ι hζ 2899 p3657_18 p3657_1 (by decide +kernel)
  have p3657_38 : (V 3657) ^ 38 = V 3282 := descent_word_chain ι hζ 3282 p3657_19 p3657_19 (by decide +kernel)
  have p3657_39 : (V 3657) ^ 39 = V 187 := descent_word_chain ι hζ 187 p3657_38 p3657_1 (by decide +kernel)
  have p3657_78 : (V 3657) ^ 78 = V 1351 := descent_word_chain ι hζ 1351 p3657_39 p3657_39 (by decide +kernel)
  have p3657_156 : (V 3657) ^ 156 = V 3938 := descent_word_chain ι hζ 3938 p3657_78 p3657_78 (by decide +kernel)
  have p3657_157 : (V 3657) ^ 157 = V 3538 := descent_word_chain ι hζ 3538 p3657_156 p3657_1 (by decide +kernel)
  have p3656_16 : (V 3656) ^ 16 = V 690 := descent_word_chain ι hζ 690 p3656_8 p3656_8 (by decide +kernel)
  have p523_1 : (V 523) ^ 1 = V 523 := pow_one _
  have p523_2 : (V 523) ^ 2 = V 101 := descent_word_chain ι hζ 101 p523_1 p523_1 (by decide +kernel)
  have p523_4 : (V 523) ^ 4 = V 3054 := descent_word_chain ι hζ 3054 p523_2 p523_2 (by decide +kernel)
  have p523_8 : (V 523) ^ 8 = V 2433 := descent_word_chain ι hζ 2433 p523_4 p523_4 (by decide +kernel)
  have p523_16 : (V 523) ^ 16 = V 523 := descent_word_chain ι hζ 523 p523_8 p523_8 (by decide +kernel)
  have hD : (V 3656+1)^157 + (V 3656)^157 = V 523 := by
    rw [hp,p3657_157,p3656_157]
    exact phi13_add_words ι ζ 3538 4057 523 (by decide +kernel)
  refine ⟨V 3656,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 690 3656 3322 (by decide +kernel)
    change V 690 + V 3656 = V 3322 at hz
    rw [← p3656_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 3322 2846 1 (by decide +kernel)
    change V 3322 * V 2846 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p523_16

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_187 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^187+x^187)^16 = (x+1)^187+x^187 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 2692+1 = V 2693 := by
    rw [← hone]
    exact phi13_add_words ι ζ 2692 1 2693 (by decide +kernel)
  have p2692_1 : (V 2692) ^ 1 = V 2692 := pow_one _
  have p2692_2 : (V 2692) ^ 2 = V 562 := descent_word_chain ι hζ 562 p2692_1 p2692_1 (by decide +kernel)
  have p2692_4 : (V 2692) ^ 4 = V 1316 := descent_word_chain ι hζ 1316 p2692_2 p2692_2 (by decide +kernel)
  have p2692_5 : (V 2692) ^ 5 = V 3999 := descent_word_chain ι hζ 3999 p2692_4 p2692_1 (by decide +kernel)
  have p2692_10 : (V 2692) ^ 10 = V 1023 := descent_word_chain ι hζ 1023 p2692_5 p2692_5 (by decide +kernel)
  have p2692_11 : (V 2692) ^ 11 = V 2380 := descent_word_chain ι hζ 2380 p2692_10 p2692_1 (by decide +kernel)
  have p2692_22 : (V 2692) ^ 22 = V 3495 := descent_word_chain ι hζ 3495 p2692_11 p2692_11 (by decide +kernel)
  have p2692_23 : (V 2692) ^ 23 = V 3943 := descent_word_chain ι hζ 3943 p2692_22 p2692_1 (by decide +kernel)
  have p2692_46 : (V 2692) ^ 46 = V 2370 := descent_word_chain ι hζ 2370 p2692_23 p2692_23 (by decide +kernel)
  have p2692_92 : (V 2692) ^ 92 = V 3571 := descent_word_chain ι hζ 3571 p2692_46 p2692_46 (by decide +kernel)
  have p2692_93 : (V 2692) ^ 93 = V 3110 := descent_word_chain ι hζ 3110 p2692_92 p2692_1 (by decide +kernel)
  have p2692_186 : (V 2692) ^ 186 = V 1684 := descent_word_chain ι hζ 1684 p2692_93 p2692_93 (by decide +kernel)
  have p2692_187 : (V 2692) ^ 187 = V 1657 := descent_word_chain ι hζ 1657 p2692_186 p2692_1 (by decide +kernel)
  have p2693_1 : (V 2693) ^ 1 = V 2693 := pow_one _
  have p2693_2 : (V 2693) ^ 2 = V 563 := descent_word_chain ι hζ 563 p2693_1 p2693_1 (by decide +kernel)
  have p2693_4 : (V 2693) ^ 4 = V 1317 := descent_word_chain ι hζ 1317 p2693_2 p2693_2 (by decide +kernel)
  have p2693_5 : (V 2693) ^ 5 = V 62 := descent_word_chain ι hζ 62 p2693_4 p2693_1 (by decide +kernel)
  have p2693_10 : (V 2693) ^ 10 = V 1364 := descent_word_chain ι hζ 1364 p2693_5 p2693_5 (by decide +kernel)
  have p2693_11 : (V 2693) ^ 11 = V 3310 := descent_word_chain ι hζ 3310 p2693_10 p2693_1 (by decide +kernel)
  have p2693_22 : (V 2693) ^ 22 = V 2345 := descent_word_chain ι hζ 2345 p2693_11 p2693_11 (by decide +kernel)
  have p2693_23 : (V 2693) ^ 23 = V 496 := descent_word_chain ι hζ 496 p2693_22 p2693_1 (by decide +kernel)
  have p2693_46 : (V 2693) ^ 46 = V 2805 := descent_word_chain ι hζ 2805 p2693_23 p2693_23 (by decide +kernel)
  have p2693_92 : (V 2693) ^ 92 = V 2252 := descent_word_chain ι hζ 2252 p2693_46 p2693_46 (by decide +kernel)
  have p2693_93 : (V 2693) ^ 93 = V 2206 := descent_word_chain ι hζ 2206 p2693_92 p2693_1 (by decide +kernel)
  have p2693_186 : (V 2693) ^ 186 = V 854 := descent_word_chain ι hζ 854 p2693_93 p2693_93 (by decide +kernel)
  have p2693_187 : (V 2693) ^ 187 = V 1564 := descent_word_chain ι hζ 1564 p2693_186 p2693_1 (by decide +kernel)
  have p2692_8 : (V 2692) ^ 8 = V 1176 := descent_word_chain ι hζ 1176 p2692_4 p2692_4 (by decide +kernel)
  have p2692_16 : (V 2692) ^ 16 = V 450 := descent_word_chain ι hζ 450 p2692_8 p2692_8 (by decide +kernel)
  have p101_1 : (V 101) ^ 1 = V 101 := pow_one _
  have p101_2 : (V 101) ^ 2 = V 3054 := descent_word_chain ι hζ 3054 p101_1 p101_1 (by decide +kernel)
  have p101_4 : (V 101) ^ 4 = V 2433 := descent_word_chain ι hζ 2433 p101_2 p101_2 (by decide +kernel)
  have p101_8 : (V 101) ^ 8 = V 523 := descent_word_chain ι hζ 523 p101_4 p101_4 (by decide +kernel)
  have p101_16 : (V 101) ^ 16 = V 101 := descent_word_chain ι hζ 101 p101_8 p101_8 (by decide +kernel)
  have hD : (V 2692+1)^187 + (V 2692)^187 = V 101 := by
    rw [hp,p2693_187,p2692_187]
    exact phi13_add_words ι ζ 1564 1657 101 (by decide +kernel)
  refine ⟨V 2692,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 450 2692 2886 (by decide +kernel)
    change V 450 + V 2692 = V 2886 at hz
    rw [← p2692_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 2886 1586 1 (by decide +kernel)
    change V 2886 * V 1586 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p101_16

end

section

open OMA.S_oeis_a401119

def twentyRejectCode (u : ℕ) : ℕ := (0x2310000000000001ba8c000003370019600000002d7000006e4008e4cf0000000000cd8000038565400003ae0020e00000b59d20030c000006e056000008e00033bac00130000000000000310cd4000011e00029e100065000001aa00000eb7780000083400002e70029ab540074400003adc540000272002af70400156fb001e1000008dd1a0000033400ebdf7000004bc00000000001700000003ae003afc3c00cd02c002ea0000047400000000a000e36be0014464c00000000025d6a4000038a0026deb000ddd68002c500000830000000000000b9bac00324a6400b50000000074000003ae00190eb000c537200000000009c40000000ab800700000034a15000be80000000780000007d000918d800466aa0016d000003325a00000eb8007d95a001a6000004b800000b6000000003e000000580000361001bc00000eb4d100000eb800c385800132cf4000ac000039dba40000274001e3470000006900000000000c6c000000e3000af7ac0032650c006480000350000000007f0016f970006a1080000000000e2450000009b000ebec200328dd8005c400003a1b1000000000024b82c000000000249000000020900000b9400ebcf600000c8c00a6000000a5b4c0000283002470000073d7f000df00000eb4000000066400ebe1100000c4c00dc400002fe00000002ed000009c000000000000000000ab4f4000006fc00001e600000d240014c00003adbe400000e200296000007a40000223000001f22000000240008d6d10000046000aa400001485b00000281000ba32c00964790024500000eb400000007d400567ac001cd6940000000001554b400000a0000dd2d400000000008d000000f4000000000000057ac0000100000d8000000006ec0000197002d8eb000340000000000000eb60f00000c340015c00000004c400cf0000011f0a800001ab00379e7000ba29b00000000009ceb0000007880046fac001f8000001a000003ad00000002eb000000c000afd450000000000e2e6e00000af000ebd8300000c940050800003ad64400003ae003afd3c000034b00288000001f892000005b80096cf20015b69c0041c000003f00000001bd000c8e20001653300000000009d5e400000eb800b066000000c9c00dd400000805c0000000000051e8000b0f290010b000000024c000009280082b01000f700000000000028492000000e0003af00000820000029400000b900000000eb8003d442001e700000c8800000e3a5c00002240022129000b4800001fc00000a08bb00000918000021e00000738005f800000a1378000008e003afeb000000020023300000662d900000eb800841d40000000000c4800001acdc000003ae002b1bf400001f90001900000bb00000000000009bd6a001840000000000003ad000000028900093ab0003cd5c000b8000006f8c900000000007946b0026100000d200000000148000010c0024deb000be0f8000a7000003840000000a540000000000437a000000000022588800001fd000bc1ec0087c00001570000023c00000008d000b4000001d50000048400003adaa0000001a0000051c005ad850000000000a0094000002e400329350006c960001e0000010d91000000a8003afeb00000044000e5000007d0bd0000056000ebc040000073000690000001b00000003ae00095550004b06d00000000002a40000000370002d3ac000050000000000003ad2300000000003af0f000000060001d00000000000000005000ebc08000090000000000003add7c00003ae0035e000006ea30000000000065b5d00000b5c00ebdb90023933c00000000033600000001950035ceb00083800002d600000c3000000001580000238000ce000004c000003adcec0000335003af478000a78400194000006ab6500000de000e6e0d00000b9c00a6800001d10000000315003af9c800abdc10005500000784000000046800ebccd000007dc00000000000019c00003ae0033aeb0000030f0033400000ba80000000000000bc280038daf800510000000000000001a900364e28009b4000037700000b179a00000eb80060800002e600000c9000002d450400001d0003afeb000640000031400000eb40000000eb800d3aae001c000000d2800002faa1c00001e0000001f4002463600119000005b40000000968003c7ac001f656800698000012e4180000000000660f8000001600000000006f3390000034400e1fac0030e160004c8000002b00000002e9003af9d00078d1c0000000000eb42e00000b000097f8c002bd00000c980000192dd00000000000001fc005be5c001a800000003630000014000e7e6c00000b0800ca0000017142800002c4003990000092e0b0000000000925810000082400c02e5000003d800000000029800000002d300140a0c0091c00001cf0000037c0000000eb8000019900000844000000000371a7400003ae003afbb400002700000000000eb74d000003d000105bf00000798000000000053c8400002f90028638800a5800001e90000088c00000008800028c9000235b440000000002a97ec000016c003afa04002e8cb0025900000914f00000000000875f5001590000073400000005f4000012d0010528000374b500000000002346500000eb800ebc00000150000000400003608c800001bb0033865c00b6000000d000000eb7860000083c0074f0d0005700000000000033cc44000002a000006ac00de79c002e800000eb40000000ac000bf1e20011b000007e0000006806000003ae0002dbac0000030002bf000000025e000009b8005a6bc0000060c000000000142000000019100373eb0000034f0000000000a20000000024800aad6e0025b3c80056c00001072dc0000000003626f4003238800059000000039e00000790001abac002c1980000000000375d4400001700010900000147a0002c30000042f980000093000ebe4a0020ac04003dc00003ad29800002480018038000000000020800000a52ff0000000000003ac000f51080079c00003220000000297003af89000884a4002d2000007f149000002ec001ea460000087800000000017e55800000de003af238000000000000000008cc0000000b6400003ac0021075000000000031248000003700029ceb000ac6fd0000000000064000000000000518000026f5a800610000000000000003ae0034ca240024eac000f3000002e04000000324004d000001e51ac0098400003482040000052003204300093400002f80000029e8500000eb800ebe95000000000010c00003ad3900000222000007f4002f07b0021f0000055ca200000eb80000e34002d00000075400001216b400002a8001fa06800001470016b00000eb4000000025000574b9000ca4d4001b000000780000000244000f92a0000000000000000003961c000002f400ebd58000000100000000001a400000000000017ceb000255540012c000000010400000eb800114dc000b40000001400003ad070000008c00064000000003c00000000000740000000eb80001c14000000200002400003ad000000035f00231eb000d7800001ba00000eb73700000d7400002d7000006e4008e4000000000000003ae0038565400d70000020e00000b59d200000eb8006e056000008e0003380000130000000033b00310cd4000011e00029000006500000000d9400ebf780039b83400000000029ab5400003ae003afc540000272002af00000156fb00000000008dd1a000003340000000000004bc000006700017eb000ce8000000000000cd02c00000eb800474000002f0a000e34000014464c00000000025d6a400d938a0026d00000ddd6800000e6800833ac0018200000b980000324a6400001410000074000000000019000000c537200000eb8009c7ac0034eab800700000034a150000028700000780000007d0009100000466aa00000eb8003325a000f1000007d800001a60000000106000b6000001983e0000000000eb76100000ce400ebcd10038700000c380000132cf400000000039dba40000274001e30000000069000000b8000c6c00025fe3000af4000032650c000037400350000000007f0016f000006a10800000d8c00e24500039f9b0000000000328dd8000010a003a1b1000e64000024b00000eb40000000604000020900300b940000000003adc8c00003ae000a5b4c0050283002470000073d7f00000eb800ebfac000006640000000003adc4c000029d002feeb000002ed0000000000eb40000000d3400ab4f4000416fc0000000003add240000321003afbe400a18e200296000007a40000000000001f220000a3240008d4000000046000001fb001485b00000281000ba0000096479000003c000ebc000021d7d40056400001cd694000017d001554b400414a0000dd000000000000000194000f7ac000000000005400000010000000232000006ec00ce197002d8000003400000000e1800ebe0f001d3c340015c00003ad4c400003110011f0a800001ab0037900000ba29b00000eb8009ceb0002fc7880046c00001f80000000018003afeb0000b6eb0000000000afd450000097800e2e6e00169af00000000003adc940000000003af64400dcc0000000000000034b00000000001f892002ab5b80096c000015b69c00000b70003f00000d89bd000c8000001653300000e78009d5e40006a00000b0400003adc9c0000351000805c000424000005100000b0f2900000e60000024c000009280082800000f700000000a60028492000600e000000000008200000000bfc00b900000000000003d400001e700000003ae000e3a5c00002240022100000b48000000052400a08bb0007a9180000000003ad7380000156000a1378000008e0000000000eb4020000000000662d9000000000084000000000000000120001acdc000a7000002b100000eb5f900000eb800bb00000146000009bc000018400000003ae003afeb000d328900093000003cd5c00000100006f8c90013400000794000026100000000810000014800c810c0024d00000be0f800000a1400387ac00000a540000000000437a000000e40022588800001fd000bc0000087c00000002880023fac000038d000b4000001d500000001ad003afaa0007e81a00000000005ad8500000eb800a00940015d2e400328000006c96000000000010d910003e4a800000000000004400000870007d0bd0000056000000000000073000003ae0001b000005f00000095000004b06d00000410002a7ac00045370002d00000005000000001c003af23000190000000000000eb40600000eb800003ac0000705000000000000900000003ae003afd7c008c4000035e000006ea3000000cdc0065b5d00000b5c00000000023933c00003ae00336eb000e15950035c00000838000000074800c33ac001b81580000000000ce0000000000003afcec00c433500000000000a78400000000006ab6500000de000e6c0000000b9c00002d5001d1eb000003150000000000abdc100000bec0078400002374680000000003ad7dc000012f0000019c0005c000033a00000eb70f000000b000babac0011d000000bc000038daf800001930000000000975a900364000009b400000005a000b179a0020c0000060800002e60000000299002d450400001d000000000006400000000dc800ebfac0027100000d3800001c00000000054002faa1c00001e000000000002463600000aa8005b7ac000cc968003c400001f656800000000012e418002d80000066000000001600000d84006f3390000034400e1c000030e160000033d0002b00000e76e9000000000078d1c000001a400ebc2e00031b000097c00002bd000000014300192dd000d400000000000005be5c0000042000003630038914000e7c00003adb0800003760017142800e86c4003990000092e0b00000eb800925810000082400c0000003ad3d8000032300298eb000296d3001400000091c00000005fc0037fac000000000000000003ad844000031300371a7400bf8000000000000002700000000000ebf4d002ad3d0001040000000798000034900053c8400002f90028600000a580000000eb80088c000007c8800028c0000235b440000118002a97ec005216c00000000002e8cb000001e400914f00000000000874000015900000001a5000005f4005552d0010500000374b500000eb800234650003d00000000000001500000003ae003608c800001bb0033800000b60000000000000ebf860000083c0074c000005700000001310033cc440047c2a0000000000de79c00000a6c00ebfac00273ac000bf0000011b00000000000006806000000000002d000000003000000514000025e0038b9b8005a400003ad60c00003250014200000001910037300000eb74f00000d2c00a20000007e24800aac000025b3c800001a7001072dc000fc00003620000032388000004cc000039e00275790001a800002c1980000032700375d4400201700010900000147a000000ca40042f980000093000000000020ac0400003ae003af29800a12480018000000eb40000000eb800a52ff002e40000000000000f510800003ae00322eb00038e970000000000884a400000000007f149002822ec001e8000000087800001ce0017e55800284de0000000000eb40000000008008cc0000198b6400000000021075000003ae00312480006b3700029c00000ac6fd000007e400067ac002ec00000518000026f5a800003ae00000eb000000000034c0000024eac00000570002e040001be324004d000001e51ac00003ae003482040000052003200000093400000003e00029e85000e100000000000000000000001e8003af390008962200000000002f07b00000eb80055ca20008f0000000c00002d00000000000001216b400002a8001fa00000001470000061400ebfac002802500057400000ca4d40000258000780000043644000f900000eb40000000110003961c001f42f40000000003ad01000001cc001a4eb00006c000017c0000025554000001b40000104000a90000011400000b40000000000003af070000008c0006400000eb43c0000001800077ac000000000001c00003ad0200000000003afeb0000035f0023100000d7800000008c000ebf3700196d740000000003ad6e400000cf00000eb000cd8000038500000d70000000000000b59d20030c000006e000000008e000003ae00130000000033b0031000000eb51e00000e100065000001aad9400000000039b83400002e70029ab5400744000000000000eb6720000070400156fb001e1000008dc00003ad33400001f7000004bc00000670001700000ce80000000c3c00cd02c002ea00000474000002f0a000002be0014464c00000000025d00000d938a00000eb800ddd68002c5e6800830000018200000003ae00324a6400b51410000000000eb40000000eb800c537200000000009c4000034eab800000000034a15000bea8700000000000007d000008d800466aa0016d0000033000000f1000000015a001a6000004b906000b6000001983e0000005800ebf61001bcce4000000000387000000005800132cf4000ac000039d00000eb674000004700000069000000b8000c4000025fe3000003ae0032650c0064b7400350000000007f00000970006a10800000d8c00e24000039f9b000002c200328dd8005c50a003a100000e64000000082c00ebfac00249604000000000300b9400000f6003afc8c00a6000000a50000050283000000000073d7f000df0000000000000006640000211003afc4c00dc69d002fe00000eb6ed000009c000ebc0000000d3400ab400000416fc00001e6003afd240014f210000000000a18e200000000007a7ac00223000001f000000a324000002d10000046000aa5fb0014800000eb6810000032c0096479002453c000000000021d7d400003ae001cd694000017d0015500000414a0000002d400003ac0008d194000f400003ad00000003ae00001eb000d82320000000000ce19700000eb8003400000000e180000000001d3c340000000003af4c400cf3110011f00000001ab00000e7000ba29b00000000009cc00002fc78800003ae001f8000001a01800000000000b6eb000000c000afd450000097800e2c0000169af00000183003afc9400508000000000000dcc0000000d3c000034b00288000001f800002ab5b800000f20015b69c0041cb70003f00000d89bd00000e20001653300000e78009d4000006a0000000260003afc9c00dd75100080000004240000000e8000b0f290010be600000000003ad9280000301000f7eb000000a60028400000600e00000000000823ac00294bfc00b9000000000000000042001e7eb000c8800000e300000eb6240000029000b4800001fc52400a08000007a918000021e003af738005f956000a100000eb48e00000eb800ebc020023300000660000000000000001d400000eb000c4920001ac00000a700000000bf400ebdf90001900000bb00000146000000016a00184eb000000000000000000d328900000ab0003cd5c000b8100006f80000134000000006b00261eb000d20810000000000c810c00000eb800be0f8000a7a140038400003ada540000000000437a000000e40022500000001fd000001ec0087fac001572880023c00000038d00000000001d500000485ad00000000007e81a0000051c005ad850000000000a00000015d2e400001350006c960001e0000010d000003e4a800000eb80000044000e5870007d000003ad56000000040000073000690000001b000005f00000000550004b06d00000410002a4000004537000003ae00005000000001c000000000019000000000f000ebc060001d00000000000000705000000080000900000 >>> (10*u))%1024

end

section

open OMA.S_oeis_a401119

def twentyChartRestrict (u : ℕ) : Bool :=
  tenGoodBit (u%1023) && decide (u%15=7 ∨ u%15=11 ∨ u%15=13 ∨ u%15=14)

end

section

open OMA.S_oeis_a401119

def twentyRestrictedRows : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(1023,1,1,[(0,1048575,0),(5941,183475,496100),(329096,366950,992200)]),
   (1023,7,644938,[(324095,473550,439725),(303269,707250,385400),(20826,798475,611925)]),
   (1023,877,822139,[(110030,541200,304425),(130196,79950,972725),(331115,718525,461250)]),
   (1023,19,551114,[(128119,127100,909175),(361027,486875,27675),(791398,462275,878425)]),
   (1023,700,36648,[(294614,551450,730825),(64407,47150,759525),(23746,628325,146575)]),
   (1023,23,885217,[(128119,127100,909175),(807027,346450,239850),(594836,544275,505325)]),
   (1023,89,20827,[(297177,220375,382325),(787538,22550,716475),(51527,378225,530950)]),
   (1023,25,900776,[(123714,550425,786175),(353144,58425,343375),(340514,618075,754400)]),
   (1023,532,382562,[(115677,641650,243950),(529558,924550,708275),(309136,235750,498150)]),
   (1023,35,1,[(0,1048575,0),(324095,473550,439725),(555653,947100,879450)]),
   (1023,380,1,[(0,1048575,0),(19447,845625,710325),(351281,642675,372075)]),
   (1023,37,75677,[(800387,657025,356700),(647080,483800,690850),(905403,959400,337225)]),
   (1023,553,632462,[(103047,1044475,418200),(26352,926600,198850),(653269,698025,746200)]),
   (1023,43,799737,[(128119,127100,909175),(35411,731850,493025),(268326,423325,56375)]),
   (1023,571,324741,[(820121,918400,993225),(529559,708275,924550),(335981,24600,1022950)]),
   (1023,47,1,[(0,1048575,0),(324095,473550,439725),(555653,947100,879450)]),
   (1023,653,1,[(0,1048575,0),(629948,236775,744150),(324095,473550,439725)]),
   (1023,49,813017,[(795062,623200,303400),(345063,953250,781050),(641181,875350,995275)]),
   (1023,856,802401,[(546691,705200,763625),(611834,100450,51250),(60578,477650,62525)]),
   (1023,53,1,[(0,1048575,0),(889774,662150,444850),(54929,386425,831275)]),
   (1023,830,1,[(0,1048575,0),(292405,490975,508400),(590298,557600,17425)]),
   (1023,59,124472,[(324095,473550,439725),(8351,316725,809750),(653269,698025,746200)]),
   (1023,971,822139,[(309768,67650,169125),(4686,252150,1029100),(347775,728775,425375)]),
   (1023,61,573018,[(800387,657025,356700),(548904,482775,789250),(550226,937875,788225)]),
   (1023,805,560267,[(801563,874325,380275),(294615,730825,551450),(816535,180400,488925)]),
   (1023,71,351280,[(332477,679575,290075),(536946,777975,405900),(1402,893800,774900)]),
   (1023,317,110030,[(913395,691875,300325),(861877,338250,135300),(788939,173225,119925)]),
   (1023,73,629948,[(324095,473550,439725),(857189,861000,272650),(106271,336200,289050)]),
   (1023,1009,309769,[(536946,777975,405900),(392734,750300,792325),(905068,188600,940950)]),
   (1023,85,857189,[(5941,183475,496100),(387371,603725,217300),(370598,818975,280850)]),
   (1023,91,640260,[(321226,863050,141450),(4687,1029100,252150),(41518,903025,938900)]),
   (1023,697,388177,[(884492,282900,677525),(606927,713400,265475),(1403,774900,893800)]),
   (1023,101,1,[(0,1048575,0),(324095,473550,439725),(555653,947100,879450)]),
   (1023,314,1,[(0,1048575,0),(351281,642675,372075),(629948,236775,744150)]),
   (1023,115,802401,[(89787,1036275,499175),(303269,707250,385400),(896230,976825,219350)]),
   (1023,427,369373,[(562013,585275,684700),(5940,496100,183475),(119186,39975,1010650)]),
   (1023,125,1,[(0,1048575,0),(324095,473550,439725),(555653,947100,879450)]),
   (1023,311,1,[(0,1048575,0),(324095,473550,439725),(555653,947100,879450)]),
   (1023,167,571065,[(575356,969650,1043450),(876434,246000,891750),(624144,997325,49200)]),
   (1023,974,596855,[(608180,412050,153750),(31015,148625,1034225),(2275,839475,837425)]),
   (1023,173,54928,[(575356,969650,1043450),(301719,185525,326975),(364507,480725,881500)]),
   (1023,887,637986,[(595694,194750,379250),(637986,855875,160925),(885915,545300,673425)]),
   (1023,179,546691,[(800387,657025,356700),(266003,529925,965550),(299637,242925,556575)]),
   (1023,983,38941,[(42836,510450,229600),(891725,828200,161950),(605161,835375,355675)]),
   (1023,235,618441,[(128119,127100,909175),(89787,1036275,499175),(322386,619100,572975)]),
   (1023,949,893956,[(557330,932750,171175),(332477,679575,290075),(637987,160925,855875)]),
   (1023,343,1,[(0,1048575,0),(324095,473550,439725),(95164,181425,150675)]),
   (15,1,1,[(0,1048575,0),(265666,489335,908765),(544809,978670,768955)])]

end

section

open OMA.S_oeis_a401119

def twentySubfieldChartCheck (u : ℕ) : Bool :=
  if Nat.gcd u 5115=1 ∧ twentyChartRestrict u=false then
    let c := twentyRejectCode u
    match twentyRestrictedRows[c/20]? with
    | none => false
    | some p => decide (p.1 ∣ 5115 ∧ p.2.1≠0 ∧ (2^(c%20)*u)%p.1=p.2.1)
  else true

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem twenty_rejected_projection_chart : (List.range 5115).all twentySubfieldChartCheck=true := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

def twentyPeriodicRowCheck (row : ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  let (m,r,b,ps) := row
  twentyLogRowCheck (r,b,ps) && ps.all (fun t =>
    decide ((t.2.1*m)%1048575=0 ∧ (t.2.2*m)%1048575=0))

end

section

variable {R : Type*} [CommRing R]

def packedValue (z : R) : ℕ → ℕ → R
  | 0, _ => 0
  | w+1, a => (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)

end

section

open Polynomial

noncomputable def packedModelPolynomial (K : Type*) [CommRing K] (w red : ℕ) : K[X] :=
  X^w - packedValue X w red

end

section

open Polynomial

theorem packed_value_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (w a : ℕ) : f (packedValue z w a) = packedValue (f z) w a := by
  induction w generalizing a with
  | zero => exact map_zero f
  | succ w ih =>
    change f ((if a.testBit 0 then 1 else 0)+z*packedValue z w (a/2)) =
      (if a.testBit 0 then 1 else 0) + f z * packedValue (f z) w (a/2)
    rw [map_add, map_mul, ih]
    cases a.testBit 0 <;> simp

end

section

variable {R : Type*} [CommRing R]

theorem packed_value_zero (z : R) (w : ℕ) : packedValue z w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [packedValue, ih]

end

section

variable {R : Type*} [CommRing R]

theorem packed_value_one (z : R) {w : ℕ} (hw : 0 < w) : packedValue z w 1 = 1 := by
  cases w with
  | zero => omega
  | succ w => simp [packedValue, packed_value_zero]

end

section

variable {R : Type*} [CommRing R]

theorem packed_value_congr (z : R) (w a b : ℕ)
    (h : ∀ i < w, a.testBit i = b.testBit i) : packedValue z w a = packedValue z w b := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2) =
      (if b.testBit 0 then 1 else 0) + z * packedValue z w (b/2)
    rw [h 0 (Nat.zero_lt_succ w), ih (a/2) (b/2) (fun i hi => by
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact h (i+1) (by omega))]

end

section

variable {R : Type*} [CommRing R]

theorem packed_value_mod (z : R) (w a : ℕ) :
    packedValue z w (a % 2 ^ w) = packedValue z w a := by
  apply packed_value_congr
  intro i hi
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

end

section

variable {R : Type*} [CommRing R]

theorem packed_value_xor (z : R) (h2 : (1:R)+1=0) (w a b : ℕ) :
    packedValue z w (a ^^^ b) = packedValue z w a + packedValue z w b := by
  induction w generalizing a b with
  | zero => simp [packedValue]
  | succ w ih =>
    have hbit (x y : Bool) : (if x ^^ y then (1:R) else 0) =
        (if x then 1 else 0) + (if y then 1 else 0) := by
      cases x <;> cases y <;> simp_all
    simp only [packedValue, Nat.testBit_xor, Nat.xor_div_two, ih, hbit, mul_add]
    ring

end

section

variable {R : Type*} [CommRing R]

theorem packed_value_high (z : R) (w a : ℕ) :
    packedValue z (w+1) a = packedValue z w a + (if a.testBit w then z^w else 0) := by
  induction w generalizing a with
  | zero => simp [packedValue]
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z (w+1) (a/2) =
      ((if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)) +
        (if a.testBit (w+1) then z^(w+1) else 0)
    rw [ih, Nat.testBit_add_one, pow_succ]
    cases (a/2).testBit w <;> simp
    ring

end

section

variable {R : Type*} [CommRing R]

theorem packed_value_X (z : R) (h2 : (1:R)+1=0) (w red a : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedX w red a) = z * packedValue z w a := by
  have hs : packedValue z (w+1) (a*2) = z * packedValue z w a := by
    simp [packedValue, Nat.testBit_zero]
  rw [packedX, packed_value_mod, packed_value_xor z h2, ← hs, packed_value_high]
  cases (a*2).testBit w <;> simp [hz, packed_value_zero]

end

section

variable {R : Type*} [CommRing R]

theorem packed_mul_aux_sound (z : R) (h2 : (1:R)+1=0) (w red a k b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMulAux w red a k b) = packedValue z w a * packedValue z k b := by
  induction k generalizing b with
  | zero => simp [packedMulAux, packedValue, packed_value_zero]
  | succ k ih =>
    rw [packedMulAux, packed_value_xor z h2, packed_value_X z h2 w red _ hz, ih]
    change packedValue z w (if b.testBit 0 then a else 0) +
      z * (packedValue z w a * packedValue z k (b/2)) =
      packedValue z w a * ((if b.testBit 0 then 1 else 0) + z * packedValue z k (b/2))
    cases b.testBit 0 <;> simp [packed_value_zero] <;> ring

end

section

variable {R : Type*} [CommRing R]

theorem packed_mul_sound (z : R) (h2 : (1:R)+1=0) (w red a b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMul w red a b) = packedValue z w a * packedValue z w b := by
  rw [packedMul, packed_value_mod, packed_mul_aux_sound z h2 w red a w b hz]

end

section

variable {R : Type*} [CommRing R]

theorem packed_pow_sound (z : R) (h2 : (1:R)+1=0) {w : ℕ} (hw : 0 < w) (red a k d : ℕ)
    (hz : z^w = packedValue z w red) (hd : d < 2^k) :
    packedValue z w (packedPow w red a k d) = packedValue z w a ^ d := by
  induction k generalizing d with
  | zero =>
    have hd0 : d=0 := by simpa using hd
    simp [packedPow, hd0, packed_value_one z hw]
  | succ k ih =>
    have hdiv : d/2 < 2^k := by
      rw [pow_succ] at hd
      omega
    have he := ih (d/2) hdiv
    have hpow : (packedValue z w a ^ (d/2)) * (packedValue z w a ^ (d/2)) =
        packedValue z w a ^ (d/2+d/2) := (pow_add _ _ _).symm
    by_cases h : d%2=1
    · simp only [packedPow, h, if_true, packed_mul_sound z h2 w red _ _ hz, he, hpow,
        ← pow_succ]
      congr 1
      omega
    · have hh : d/2+d/2=d := by omega
      simp only [packedPow, h, if_false, packed_mul_sound z h2 w red _ _ hz, he, hpow, hh]

end

section

open Polynomial

theorem packed_value_variable {R : Type*} [CommRing R] (z : R) {w : ℕ}
    (hw : 2≤w) : packedValue z w 2=z := by
  obtain ⟨k,hk⟩ : ∃ k, w=k+2 := ⟨w-2,by omega⟩
  rw [hk]
  change 0 + z * (1 + z * packedValue z k 0) = z
  rw [packed_value_zero]
  ring

end

section

open Polynomial

theorem packed_model_polynomial_divides {K : Type*} [Field K] [CharP K 2] {w red : ℕ}
    (hw : 2≤w) (hc : packedPow w red 2 (w+1) (2^w)=2) :
    packedModelPolynomial K w red ∣ (X^(2^w)-X : K[X]) := by
  let f := packedModelPolynomial K w red
  let z := AdjoinRoot.root f
  have h2 : (1 : AdjoinRoot f) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (AdjoinRoot.of f) (CharTwo.add_self_eq_zero (1 : K))
  have hz : z^w=packedValue z w red := by
    apply sub_eq_zero.mp
    have hm := AdjoinRoot.mk_self (f:=f)
    change AdjoinRoot.mk f (X^w-packedValue X w red)=0 at hm
    simpa only [map_sub, map_pow, packed_value_map, AdjoinRoot.mk_X] using hm
  have hd : 2^w < 2^(w+1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  have hp := packed_pow_sound z h2 (by omega : 0<w) red 2 (w+1) (2^w) hz hd
  rw [hc, packed_value_variable z hw] at hp
  apply (AdjoinRoot.mk_eq_zero (f := f)).mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr hp.symm

end

section

open Polynomial

theorem packed_model_exists_root {n red : ℕ} (hn : 2≤n)
    (hc : packedPow n red 2 (n+1) (2^n)=2)
    (hdeg : (packedModelPolynomial (GaloisField 2 n) n red).natDegree≠0) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  let K := GaloisField 2 n
  have hs : (X^(2^n : ℕ)-X : K[X]).Splits := by
    rw [← GaloisField.card 2 n (by omega)]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hp : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hnz : (X^(2^n : ℕ)-X : K[X])≠0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_X] at hh
    omega
  have hf := hs.of_dvd hnz (packed_model_polynomial_divides hn hc)
  obtain ⟨z,hz⟩ := hf.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne hdeg)
  refine ⟨z,sub_eq_zero.mp ?_⟩
  have he := packed_value_map (evalRingHom z) X n red
  change eval z (packedValue X n red) = packedValue (eval z X) n red at he
  rw [eval_X] at he
  simpa only [packedModelPolynomial, eval_sub, eval_pow, eval_X, he] using hz

end

section

open Polynomial

theorem packed_value_natDegree_lt {K : Type*} [Field K] (w a : ℕ) (hw : 0<w) :
    (packedValue (X : K[X]) w a).natDegree<w := by
  induction w generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      cases h : a.testBit 0 <;> simp [packedValue,h]
    · have hlow := ih (a/2) (by omega)
      change ((if a.testBit 0 then (1:K[X]) else 0) + X*packedValue X k (a/2)).natDegree<k+1
      apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · cases h : a.testBit 0 <;> simp
      · have hmul := natDegree_mul_le (p:=(X : K[X])) (q:=packedValue X k (a/2))
        rw [natDegree_X] at hmul
        omega

end

section

open Polynomial

theorem packed_model_natDegree {K : Type*} [Field K] {w : ℕ} (hw : 0<w) (red : ℕ) :
    (packedModelPolynomial K w red).natDegree=w := by
  have he := packed_value_natDegree_lt (K:=K) w red hw
  rw [packedModelPolynomial, natDegree_sub_eq_left_of_natDegree_lt (by
    rwa [natDegree_X_pow]), natDegree_X_pow]

end

section

open Polynomial

theorem packed_model_exists_root_of_frob {n red : ℕ} (hn : 2≤n)
    (hc : packedPow n red 2 (n+1) (2^n)=2) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  exact packed_model_exists_root hn hc (by
    rw [packed_model_natDegree (by omega : 0<n)]
    omega)

end

section

def packed20OrderChecks : List (ℕ × ℕ) :=
  [(3,810475),(5,544808),(11,97118),(31,324094),(41,21386)]

end

section

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed20_model_checks :
    packedPow 20 9 2 21 (2^20)=2 ∧ packedPow 20 9 2 20 1048575=1 ∧
      packed20OrderChecks.all (fun pt =>
        packedMul 20 9 ((packedPow 20 9 2 20 (1048575/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

end

section

open Polynomial

theorem packed_model_order_of_certificates {K : Type*} [Field K] [CharP K 2] {n red : ℕ}
    (hn : 2≤n) (z : K) (hz : z^n=packedValue z n red)
    (hfull : packedPow n red 2 n (2^n-1)=1)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ 2^n-1 → ∃ t : ℕ,
      packedMul n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t=1) :
    orderOf z=2^n-1 := by
  have h2 := CharTwo.add_self_eq_zero (1:K)
  have hpos : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hs (d : ℕ) (hd : d<2^n) : packedValue z n (packedPow n red 2 n d) = z^d := by
    simpa only [packed_value_variable z hn] using
      packed_pow_sound z h2 (by omega : 0<n) red 2 n d hz hd
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [← hs (2^n-1) (by omega), hfull, packed_value_one z (by omega)]
  · intro p hp hd he
    obtain ⟨t,ht⟩ := hprime p hp hd
    have hh := packed_mul_sound z h2 n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t hz
    have hlt : (2^n-1)/p < 2^n := (Nat.div_le_self _ _).trans_lt (by omega)
    rw [ht, packed_value_one z (by omega), packed_value_xor z h2,
      hs _ hlt, packed_value_one z (by omega), he, h2, zero_mul] at hh
    exact one_ne_zero hh

end

section

theorem packed20_prime_check_index {p : ℕ} (hp : p.Prime) (hd : p∣1048575) :
    ∃ v : ℕ, (p,v)∈packed20OrderChecks := by
  have hh := hp.mem_primeFactors hd (by decide : (1048575 : ℕ)≠0)
  have ht : (1048575 : ℕ).primeFactors={3,5,11,31,41} := by decide +kernel
  rw [ht] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · exact ⟨810475,by decide⟩
  · exact ⟨544808,by decide⟩
  · exact ⟨97118,by decide⟩
  · exact ⟨324094,by decide⟩
  · exact ⟨21386,by decide⟩

end

section

open Polynomial

theorem packed_model_bijective {n red : ℕ} (hn : 2≤n) (z : GaloisField 2 n)
    (hz : z^n=packedValue z n red) (ho : orderOf z=2^n-1) :
    Function.Bijective (fun a : Fin (2^n) => packedValue z n a.val) := by
  classical
  let K := GaloisField 2 n
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Nat.card K=2^n := GaloisField.card 2 n (by omega)
  have hpos : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hne : z≠0 := by
    intro h
    have hh := pow_orderOf_eq_one z
    rw [ho,h,zero_pow (by omega : 2^n-1≠0)] at hh
    exact zero_ne_one hh
  let u : Kˣ := Units.mk0 z hne
  have hu : orderOf u=2^n-1 := (orderOf_units (y:=u)).symm.trans ho
  let g : Fin (2^n-1) → Kˣ := fun i=>u^i.val
  have hg : Function.Injective g := by
    intro i j hij
    have hh := pow_eq_pow_iff_modEq.mp (show u^i.val=u^j.val from hij)
    rw [hu] at hh
    exact Fin.ext (hh.eq_of_lt_of_lt i.isLt j.isLt)
  have hcard : Fintype.card (Fin (2^n-1))=Fintype.card Kˣ := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units, hc]
  have hsur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩).2
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    by_cases hx : x=0
    · let a : Fin (2^n) := ⟨0,by omega⟩
      exact ⟨a,(packed_value_zero z n).trans hx.symm⟩
    · obtain ⟨i, hi⟩ := hsur (Units.mk0 x hx)
      have hpow : z^i.val=x := congrArg Units.val hi
      let word := packedPow n red 2 n i.val
      refine ⟨⟨word % 2^n, Nat.mod_lt _ (by omega)⟩, ?_⟩
      change packedValue z n (word % 2^n)=x
      rw [packed_value_mod]
      have hh := packed_pow_sound z (CharTwo.add_self_eq_zero (1:K)) (by omega : 0<n)
        red 2 n i.val hz (i.isLt.trans (by omega : 2^n-1 < 2^n))
      exact hh.trans (by rw [packed_value_variable z hn, hpow])
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]

end

section

theorem packed20_canonical_model :
    ∃ z : GaloisField 2 20, z^20=packedValue z 20 9 ∧
      Function.Bijective (fun a : Fin (2^20) => packedValue z 20 a.val) := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n:=20) (red:=9) (by decide)
    packed20_model_checks.1
  have ho := packed_model_order_of_certificates (by decide : 2≤20) z hz
    packed20_model_checks.2.1 (by
      intro p hp hd
      obtain ⟨v,hv⟩ := packed20_prime_check_index hp hd
      exact ⟨v,beq_iff_eq.mp (List.all_eq_true.mp packed20_model_checks.2.2 (p,v) hv)⟩)
  exact ⟨z,hz,packed_model_bijective (by decide : 2≤20) z hz ho⟩

end

section

def packedWindowCheck (w red width table step : ℕ) : Bool :=
  (packedWindowEntry w table 0 == 1) &&
  (List.range (width-1)).all (fun i =>
    packedWindowEntry w table (i+1) == packedMul w red (packedWindowEntry w table i) step)

end

section

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem twenty_window_table_checks :
    packedWindowCheck 20 9 1024 twentyLowerTable 2 = true ∧
    packedWindowCheck 20 9 1024 twentyUpperTable 286979 = true ∧
    packedPow 20 9 2 11 1024 = 286979 := by decide +kernel

end

section

theorem packed_window_entry_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) {w red width table step : ℕ} (hw : 0<w)
    (hz : z^w = packedValue z w red) (h : packedWindowCheck w red width table step = true) :
    ∀ i < width, packedValue z w (packedWindowEntry w table i) = (packedValue z w step)^i := by
  simp only [packedWindowCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨h0,hs⟩ := h
  intro i
  induction i with
  | zero =>
    intro _
    rw [h0, packed_value_one z hw, pow_zero]
  | succ i ih =>
    intro hi
    have hstep := hs i (List.mem_range.mpr (by omega))
    rw [hstep, packed_mul_sound z (CharTwo.add_self_eq_zero _) w red _ _ hz,
      ih (by omega), pow_succ]

end

section

theorem twenty_window_product_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) (hz : z^20=packedValue z 20 9) {j : ℕ} (hj : j<1048576) :
    packedValue z 20 (twentyWindowProduct j) = (packedValue z 20 2)^j := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  have jump : packedValue z 20 286979 = (packedValue z 20 2)^1024 := by
    rw [← twenty_window_table_checks.2.2]
    exact packed_pow_sound z h2 (by decide) 9 2 11 1024 hz (by decide)
  unfold twentyWindowProduct
  rw [packed_mul_sound z h2 20 9 _ _ hz,
    packed_window_entry_sound z (by decide) hz twenty_window_table_checks.1 _ (Nat.mod_lt _ (by decide)),
    packed_window_entry_sound z (by decide) hz twenty_window_table_checks.2.1 _ (by omega),
    jump, ← pow_mul, ← pow_add, Nat.mod_add_div]

end

section

theorem packed_periodic_pow {K : Type*} [Monoid K] (g : K) {m : ℕ} (hg : g^m=1) (j : ℕ) :
    g^(j%m) = g^j := by
  calc
    g^(j%m) = g^(j%m) * (g^m)^(j/m) := by rw [hg,one_pow,mul_one]
    _ = g^j := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

end

section

theorem twenty_log_power_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) (hz : z^20=packedValue z 20 9) {d l : ℕ} (hd : 0<d) (hl : l≤1048575) :
    packedValue z 20 (twentyLogPower d l) = (packedValue z 20 (twentyLogInput l))^d := by
  by_cases h : l=1048575
  · simp only [twentyLogPower,twentyLogInput,h,if_true,packed_value_zero,
      zero_pow (by omega : d ≠ 0)]
  · have hg : (packedValue z 20 2)^1048575 = 1 :=
      (packed_pow_sound z (CharTwo.add_self_eq_zero _) (by decide) 9 2 20 1048575 hz
        (by decide)).symm.trans ((congrArg (packedValue z 20) packed20_model_checks.2.1).trans
          (packed_value_one z (by decide)))
    have hm : (l*d)%1048575 < 1048576 := (Nat.mod_lt _ (by decide : 0<1048575)).trans
      (by decide : 1048575<1048576)
    simp only [twentyLogPower,twentyLogInput,if_neg h,twenty_window_product_sound z hz hm,
      twenty_window_product_sound z hz (by omega : l<1048576), ← pow_mul]
    exact packed_periodic_pow _ hg _

end

section

open OMA.S_oeis_a401119

theorem twenty_log_pair_sound {K : Type*} [Field K] [CharP K 2] (z : K)
    (hz : z^20=packedValue z 20 9) {d b u l r : ℕ} (hd : 0<d)
    (h : twentyPairLogCheck d b (u,l,r)=true) :
    u<1048576 ∧ (u ^^^ 1)<1048576 ∧
    (packedValue z 20 u+1)^d+(packedValue z 20 u)^d=packedValue z 20 b := by
  simp only [twentyPairLogCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨hu,hv,hl,hr,hi,hj,hb⟩ := h
  refine ⟨hu,hv,?_⟩
  have hout := congrArg (packedValue z 20) hb
  rw [packed_value_xor z (CharTwo.add_self_eq_zero _),
    twenty_log_power_sound z hz hd hr, twenty_log_power_sound z hz hd hl,
    hi,hj,packed_value_xor z (CharTwo.add_self_eq_zero _),packed_value_one z (by decide)] at hout
  exact hout

end

section

open OMA.S_oeis_a401119

theorem twenty_log_collision_six {d b : ℕ} {ps : List (ℕ × ℕ × ℕ)}
    (h : twentyLogRowCheck (d,b,ps)=true) : 6≤diffUnif 20 d := by
  classical
  obtain ⟨z,hz,hi⟩ := packed20_canonical_model
  simp only [twentyLogRowCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨hd,hcard,hps⟩ := h
  let xs := ps.map Prod.fst
  let W := (packedPairInputs xs).toFinset
  let f := packedValue z 20
  have hrow {u : ℕ} (hu : u ∈ xs) :
      u<2^20 ∧ (u ^^^ 1)<2^20 ∧ (f u+1)^d+(f u)^d=f b := by
    obtain ⟨⟨v,l,r⟩,hp,he⟩ := List.mem_map.mp hu
    change v=u at he
    subst u
    exact twenty_log_pair_sound z hz hd (hps (v,l,r) hp)
  have hfull {x : ℕ} (hx : x ∈ W) : x<2^20 ∧ (f x+1)^d+(f x)^d=f b := by
    change x ∈ (packedPairInputs xs).toFinset at hx
    obtain ⟨u,hu,hpair⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨hr,ht,hout⟩ := hrow hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl|rfl
    · exact ⟨hr,hout⟩
    · refine ⟨ht,?_⟩
      have hp : f (u ^^^ 1)=f u+1 := by
        rw [show f (u ^^^ 1)=f u+f 1 from packed_value_xor z (CharTwo.add_self_eq_zero _) 20 u 1,
          show f 1=1 from packed_value_one z (by decide)]
      rw [hp,CharTwo.add_cancel_right,add_comm]
      exact hout
  have hinj : Set.InjOn f (W : Set ℕ) := by
    intro x hx y hy he
    let xx : Fin (2^20) := ⟨x,(hfull hx).1⟩
    let yy : Fin (2^20) := ⟨y,(hfull hy).1⟩
    exact congrArg Fin.val (hi.1 (show packedValue z 20 xx.val=packedValue z 20 yy.val from he))
  have hsz : (W.image f).card=6 := (Finset.card_image_of_injOn hinj).trans hcard
  have hsub : (↑(W.image f) : Set (GaloisField 2 20)) ⊆ differenceFiber d 1 (f b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (hfull hx).2
  have hlow := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset,hsz] at hlow
  exact hlow.trans (ncard_differenceFiber_le_diffUnif 20 d 1 (f b) one_ne_zero)

end

section

open OMA.S_oeis_a401119

theorem twenty_log_power_period {l m d r : ℕ}
    (hm : (l*m)%1048575=0) (hr : d%m=r) :
    twentyLogPower d l = twentyLogPower r l := by
  have he : l*d = l*r+(l*m)*(d/m) := by
    calc
      l*d = l*(d%m+m*(d/m)) := congrArg (l*·) (Nat.mod_add_div d m).symm
      _ = l*r+(l*m)*(d/m) := by rw [hr]; ring
  have hemod : (l*d)%1048575 = (l*r)%1048575 := by
    rw [he,Nat.add_mod,Nat.mul_mod (l*m) (d/m) 1048575,hm]
    simp only [zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  by_cases h : l=1048575
  · simp only [twentyLogPower,if_pos h]
  · simp only [twentyLogPower,if_neg h]
    exact congrArg twentyWindowProduct hemod

end

section

open OMA.S_oeis_a401119

theorem twenty_periodic_row_negative {m r b d : ℕ} {ps : List (ℕ × ℕ × ℕ)}
    (h : twentyPeriodicRowCheck (m,r,b,ps)=true) (hd : 0<d) (hr : d%m=r) :
    6≤diffUnif 20 d := by
  apply twenty_log_collision_six (b:=b) (ps:=ps)
  simp only [twentyPeriodicRowCheck,twentyLogRowCheck,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h ⊢
  obtain ⟨⟨_,hc,hps⟩,hper⟩ := h
  refine ⟨hd,hc,?_⟩
  intro t ht
  obtain ⟨u,l,s⟩ := t
  have hls := hper (u,l,s) ht
  have h1 := twenty_log_power_period (l:=l) hls.1 hr
  have h2 := twenty_log_power_period (l:=s) hls.2 hr
  simpa only [twentyPairLogCheck,h1,h2] using hps (u,l,s) ht

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem twenty_restricted_rows_checked : twentyRestrictedRows.all twentyPeriodicRowCheck=true := by
  decide +kernel

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem diffUnif_shift_mod (n d k : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : (2 ^ k * d) % (2 ^ n - 1) ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
      OMA.S_oeis_a401119.diffUnif n d := by
  calc
    OMA.S_oeis_a401119.diffUnif n ((2 ^ k * d) % (2 ^ n - 1)) =
        OMA.S_oeis_a401119.diffUnif n (2 ^ k * d) :=
      (diffUnif_mod n (2 ^ k * d) hn
        (Nat.mul_ne_zero (pow_ne_zero k (by decide)) hd) hr).symm
    _ = OMA.S_oeis_a401119.diffUnif n d := diffUnif_frobenius n d k

end

section

open OMA.S_oeis_a401119

theorem twenty_direct_residue_restrictions {d : ℕ}
    (hd : d∈(Finset.Icc 1 (2^20-2)).filter (fun j => Nat.gcd j (2^20-1)=1 ∧ diffUnif 20 j=4)) :
    tenGoodBit (d%1023)=true ∧ (d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14) := by
  obtain ⟨hr,hc,hδ⟩ := Finset.mem_filter.mp hd
  have hd0 : d≠0 := by have h := (Finset.mem_Icc.mp hr).1; omega
  let u := d%5115
  let c := twentyRejectCode u
  let k := c%20
  have hcop : Nat.Coprime d 5115 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (by decide : 5115∣1048575))
  have hgu : Nat.gcd u 5115=1 := (Nat.mod_modEq d 5115).gcd_eq.trans hcop
  have hbit : twentyChartRestrict u=true := by
    by_contra hcbit
    have hf : twentyChartRestrict u=false := by
      cases h : twentyChartRestrict u
      · rfl
      · exact (hcbit h).elim
    have hcode := List.all_eq_true.mp twenty_rejected_projection_chart u
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [twentySubfieldChartCheck,if_pos ⟨hgu,hf⟩] at hcode
    change (match twentyRestrictedRows[c/20]? with
      | none => false
      | some p => decide (p.1∣5115 ∧ p.2.1≠0 ∧ (2^k*u)%p.1=p.2.1))=true at hcode
    cases hh : twentyRestrictedRows[c/20]? with
    | none => simp only [hh,Bool.false_eq_true] at hcode
    | some p =>
      obtain ⟨m,r,b,ps⟩ := p
      simp only [hh,decide_eq_true_eq] at hcode
      obtain ⟨hm,hpos,hs⟩ := hcode
      let e := (2^k*d)%1048575
      have he : e%m=r := calc
        e%m = (2^k*d)%m := Nat.ModEq.of_dvd (hm.trans (by decide : 5115∣1048575)) (Nat.mod_modEq _ _)
        _ = (2^k*u)%m := (Nat.ModEq.of_dvd hm (Nat.mod_modEq d 5115)).symm.mul_left _
        _ = r := hs
      have he0 : e≠0 := by intro hx; apply hpos; rw [←he,hx,Nat.zero_mod]
      have hl := twenty_periodic_row_negative (List.all_eq_true.mp twenty_restricted_rows_checked
        (m,r,b,ps) (List.mem_of_getElem? hh)) (Nat.pos_of_ne_zero he0) he
      have hsame : diffUnif 20 e=diffUnif 20 d := diffUnif_shift_mod 20 d k (by decide) hd0 he0
      omega
  have h15 : u%15=d%15 := Nat.ModEq.of_dvd (by decide : 15∣5115) (Nat.mod_modEq d 5115)
  have h1023 : u%1023=d%1023 := Nat.ModEq.of_dvd (by decide : 1023∣5115) (Nat.mod_modEq d 5115)
  simpa only [twentyChartRestrict,Bool.and_eq_true,decide_eq_true_eq,h15,h1023] using hbit

end

section

open OMA.S_oeis_a401119

def twentyRefExponent (i : ℕ) : ℕ := (0x63d724ead138b5088cf070e5060e9053f502c0f010cf008ef008d13b7f53a7ab39eb736cf535ce734d35337ff2fff52fb5b2eaf32dddf2d56b2bf9f2b7e72b76f2b6f32b5552b5352b2ef2ab7d2a7bd29b6d299cb296fb27ccb27a7b279fb2795527773273eb26e9d266b325f6d25ebb25d6b25a7d259eb253f3253ed253932537524f7d24cbf24cad24aaf24a67249df249dd2492b1fefd1fdcb1fb3b1f9f31f9b51f7591f3f71f1f51ef951ed2b1ec951eba71ea991ea7b1e9f51e7251e54d1dfa51dd971db931dafd1d9591d7d91d5271d39f1d2731d1fd1cecd1cdf31cd2d1cc751bedd1bd991bd571bbb31bb3f1bac91b9b91b7f91b7af1b6e51b5dd1b59b1b3fb1b3bb1b2ef1b2cb1b2ad1b2931b1fd1affb1af7b1ac991abe51abd91aba91aad71aa7d1a5551a39319fa919f7519d5f19d3f19c9d19be919b5319adb19a8f19999197db1979f19739196e7195ef195bb193bd193b519397192d3192b5192af18fa918eef18da517f3f17ed917d5f17d3d17c6f17b99178eb17639175491735d1732d1729916fe516ef716d6316c7316be916bbf16b5316ab9168ef168d9165771631b15ff715fe915fb915fb515db715daf15bdd15b6315b57159dd1599515967158ad156e31563d155ff15599155691554715493153a91538b1536b151ab14fbd14dcd14d8f14d7314ced14cd714cbd14c7d14bfd14bcf14a9514a65149ad148db148b5147b3147731474d1473b146fb145751456d13ee913e8f13e2913dfb13d9313ae913acb13a6913a5713a4b13a3513a2d139a5137bf137991372d135fd1354f134f3134ef134b71349b133f71336d13333132ad131e7131db131a71319f12eed12da312d7312d5512cdf12bef12b7512a27128e3128a712899127931268b1264d12649125991257d124f7124bb123cb123b5122f9122cb1229f11e8d11dd911dbb11bd311ad311acd11ab31198911929116f31163b11633115a91159d11525114f7114cb1145b113e3113c5113ab112f9112d5112bb1127311237112251118b0ffdd0ffbf0ff9d0fe390fd670fd5b0fd2b0fbfb0fbe30fbd50fb5d0fab70faa90fa790fa310f9f50f96b0f9310f8e70f8c90f8b30f7150f6f70f5cb0f5c90f5c50f5890f5630f5150f3dd0f3710f2dd0f2d70f2b90f2470f2450f1eb0f1930f1330f0f70efd10eef90ee5b0ee3d0edcd0eda70ed6b0ec650ec4d0ebcf0eb4f0ea6b0ea5f0ea2f0e9b90e8c70e8a50e7d70e66b0e5d50e5cd0e5630e3fb0e3db0e3bf0e3630e3230e2af0e2490e2390de5b0ddb70dd990dd870dcb10dc990dc970dbfd0dbe30dbc70dbb90dba90db890db490da330d9c90d9150d8f70d8bb0d8ad0d8970d87f0d7a70d7450d69f0d65d0d6250d5eb0d5710d5350d4f50d49b0d3ed0d3670d2650d2470d23b0d1750d13b0d1170d0ff0d0f90cfd10cfb30cf910cf1f0ce4d0cded0cdd30cdcf0cd930cd8b0cd6d0cc4f0cbf50cbef0cbe70cbc90cb9b0cb8d0cae70cac70c93d0c9170c7eb0c7db0c6ad0c6730c64f0c6350c6290c6190c5dd0c5d70c5bd0c5b10c59f0c5750c4df0c46f0c4570c4510c4370c3d90c3bf0c3590c30d0bfd50bfb70bfa70bf5d0bf4d0bf4b0be750bddf0bd6d0bcd50bc6f0bc590bbc90bb7f0bb6d0bb510bb0f0bab90ba530b9f90b9bd0b8d90b87b0b74f0b6b10b6650b6390b6270b5a30b5730b4fd0b4a30b4470b3ed0b3d10b3cf0b3c30b2d30b2790b2450b1d30b1910b11d0b0c50b0b70afe50afd30af990af750af4f0ae6b0ae670ae4d0ae2f0add70ad9b0ad6f0acd90aca50abe90abd30abb50ab8f0ab5f0ab170aae90aacb0aa8d0aa510aa450a97f0a8cd0a8a90a88b0a7750a7630a7290a6ab0a5dd0a5d90a59d0a5770a5290a4770a4590a3ff0a3f10a3a50a3970a2590a1c30a1a709ff509fe509fd709f2b09f0d09e7d09e6f09e5909e5109e3309de709dbb09d7f09ce909c5b09be309bc909ba709b6309b4d09b3509b1709b1109af309ad909a7f09a7309a43099a9098dd098db098bd098b9097e7097df09767097570975509625095e90952d09517094df094c309479094630942b093ef093950938909377093370931d092d5092c30924b091cf091c709199090e3090df08fb908fb308f7b08f1d08f1508ebb08e6f08e4308d9b08d7908cc508cad08cab08c4508bf708bdb08bd908bd508bbd08b9d08add08a47089290890b088df088b1088ab08873087fb087ef087dd087a30877f087590872b086750867108639085a5085850857908549084ef084e3084af07fe507fc707f7f07f3307e6107e3507de907de707de307d3307caf07c7f07c6307c5507c2507bfb07beb07ba107b1907afb07af507a6507a63079cd079b107915078d907849077ef077e10773507717076870767907663076490763d075f1075eb075890754d0751f0746b074650744b073ed073d3073b10736d07357072fd07289072670725f0724d071d7071b3070c7070c30708d06ff506ff106fe906fcb06f7106f6106f5f06f2506e8906e2f06df306deb06d7f06d3706d2506ce906ccd06c3506bf906b9f06b9306b6506b2706b2306adf06acd06a57069d9069d1069a30690b068ed068b30688f06835067c3067bd06787067630671f066c5066790664d0663b065d5065a50658706511064cf064b7064b50645b0644f064210641b063e5063e3063df063a706367062e706251061e7061a50613306115060d9060cb05ff905fc505fad05f8905f6305f3505e7f05e7b05e6105e4305deb05dcb05d8f05d8305d5305cf905ced05cb905c3905c2305bfd05be705ba305b8505b2b05afd05adf05ad105a8305a6505a59059e9059590591d059170590f058e1058db058bd0589f057ef057d1057af05789057770573d057370571f056bf0563f0560b055f3055f1055ed055b1055a90558b0548b054890546d0545f0542f053e7053b905399052ff052e50526f0526d05213051bb051350511f050cb0505304ff904f3f04f2504f2104e9104e6d04e6504e5304e4704e3704df504dcf04dbd04d9304d5704d2904c8d04c5504c1504bf704bdd04bbb04b6104b2b04aed04aa504a9304a7104a6904a57049e1049bd04997048f1048ef048d1048550483d047ff047fb047f3047d5047c50477b047690472f04693046390458b0452f0452b044d7044770443f0443304423043e7043a90439d0438b0436f0434b043310432d042e9042d704271042610425f0422304217041e3041db041ad0411503fcd03fc703f8f03f6d03f3103ecf03e8303e5703e4503dc103daf03d9103d8d03d1b03cd903cbf03c6503c2b03c2503bef03bed03be903be103bd103bb103b7103af103a9703a6303a5b039f1039af0393d0393b0391f038f3038e3038d5038c5038bf038a703887037f1037cf037b70376d0373f036c703689036850366b0364d03613035f5035d5035b90358d0355d035330351d034f7034c3034430342d03415033f1033d3033ad0338f0337d0333503307032e9032db0328d0326f0326303227031f30319d031630313f031270312103119030fb030eb030e5030a902ff902fdb02fb902f9302f4702f4102f2902ec902e7502dfb02dbb02db302d9502d4702cc302c9502c9302c7702c6902c3902c1d02c1702bff02bb502ba302b6902b2d02b0902aef02aeb02a7902a7702a1d029e1029c5029650293f028ed028d50288b0285d027f5027490272f0272b026d50269b0268d026770265d026510264102605025ff025e5025d9025c70259d025610253302507024970247f024790245f0241f023e7023c50236b02353023350232f02311022f70229d022910227b0227302261021eb021c7021a1020fb020f9020db020d7020a10205f0204701ffd01fcf01f8501f7501f7301f3901e9d01e4301e0701dff01d9501d9301d4b01d3901d3501ce101c9701c8101c4901c3d01c2d01c0d01bf101bb301ba701b9501b7901b5501b3b01b3701af301ae101a7b01a6b01a6901a2d01a21019ed019e5019b70191f018fd018c7018a301849017d7017d10179b017990177701733016d90168d016610164f015e9015cb015b90159b0159701525014e3014cb014c90146f01463014350142f01415013f9013f7013f3013eb013db013bb0137b012fb012a10126d01265011fb011b901147010fd010ed010df010c9010b1010910101900ffb00fd900fc100f9d00f7700f4900ed100e8f00e7500e5700e1d00dff00ddf00dc300da300d9700d6700d3d00d2700d0d00d0100ccd00c4d00c3700c1f00bfb00bdd00bb700b9900b8700b3f00b1100af300ae500ab500a9700a7900a6d00a31009fd009a70096d00949009310092b0092300905008f5008b30083f007e5007c30079d0078b007510074b00733006d30067f006530061f006070060500601005c5005bd0059f00551004cd0049f0049d004810047300443004270041900409003fb003cd003bf003ad00373003370031900313002f9002f5002830028100227001eb001cf0016f0014900133000f7000df00095000670001d0000d >>> (20*i))%1048576

end

section

open OMA.S_oeis_a401119

def twentySurvivingOrbits : Finset (Finset ℕ) :=
  {orbit 20 983039, orbit 20 1057, orbit 20 370027}

end

section

open OMA.S_oeis_a401119

def twentyPositiveLift (e : ℕ) : Prop := e=983039 ∨ e=1057 ∨ e=370027

end

section

open OMA.S_oeis_a401119

def twentyProjectedSeed (i : ℕ) : ℕ := (0x6d3210902477e2270b784cc1ee0df04a819c03a00d >>> (13*i))%8192

end

section

open OMA.S_oeis_a401119

def twentyChartNormCode (u : ℕ) : ℕ := (0x31186006100000006080000000000000006000000000000000000000000000000000005f80000000000000000000000000000000000000000000000000000000000000000000005f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e0000000000000000000000000000000000000000000000000000000002f0000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e000000000000000000000000000000000000000000000000000000000000000000000000254000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee4b000000000000000000000000000003fc00000000000000000000000000000000000000000000000d60000000000000000a6000000000000005c00000000000000010e00002040000000000000000000000003cc00000000000000000000000000000000011c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c00000000000e80000000000000000005d8000000000000000000000000000000000001b40000000000000000000000002b8000000000000000000000000000000000000001a000000000000000000000000000000000000000012800000000000000000000000000000000000000000000000001ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ec00000000000000000000000000000000000000000000000000000000000000000007b00094000000000000000000000000000b100000000000000000000000000000001fc000000000000000000000000000000000000000000000000000000000000000e300000000000000000000000000000001aa00000000000000000000000000000000014a0000000000000000000000000000016800000000000000000000000000000000043000000000001000000000000000000000000000000000000000000000000000001e4000000000000000000000000000000000000000000000ce000000000000000000000008c000000000000000000000000000ee0000000000038000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da000000000000000000000003c0000000000000000000000001ce000000000000034800000000000000000000005d00000000000000000000000000000000b600000000000000000000000000000000000000000d800000000000000000000000000000001780000000000000000015a0000000000000000000000000000000000000000000000000000000000000000000000000000000320000000000000000000000000000000000000000000000000288000000000000000000000000000000049800000000000007400000000000000000000000000000000000000000000000000008e00000000000000000000000000000000f400000000000000000000000000000001980000000000052000000000000000000000000000000000000000000000000000000000000000000a800000000000000000000000000000000000000000000000000000000c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f4000000000000000000000000000000000000000000000000000000000000000970000000000000000000000000000000000000040400000000000000000000000020c00007a800000024800000000000000000000000000000002100000000000000006f000016000000000000000000000000000000001f400000000000000000000000000000007e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c4000000000000000000000000000000000000000000000000000000000000000006a00000000000000000000000000000000600000000000000000000000000000000000005200000000000000000000000000000000000000000680000000000000000001600000000000000000000000000000000000000000000000000000000000000040c00004280000000000000000000000003f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000788000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a0000000000000000000000000000000000000000000000022800000000000000000000000000000000000000000000000000000001da0000000000000000000000001be0c0032c000000000000000000000000000000000000000000000000000000000000000003700000005a000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200000000000000000000000000000000000000000000000001b2a9000000000000000000000000000003ac00000000000000e800000000000000000000000000000000000000000000000000073000000000000000000000000000001a2000037400000002800000000000000032400000000000005c8000000000000000000000000000000000000000000000000055000000000000016a0000000000000000009a00000000000000000000000000000000000000000000000000000000000000035800000000000000000000000000000000000000000000000000000000000000000ba00000000000000000000000000000000d4000056000000000000000000000000000160009d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001420000000000000000000000000000000000000000000000000000000000000000049000000000000000000000000000000e600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a000000000000000000000000000000000000000010400000000000000000000003c800000000000000000000000000000000000000000000000000000000000000000ca0000000000000000000000000a20000000000000000000000000000000000000000000000000000000000000000000000000000000003d000000000000000000000000000000000000000000000000005200000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000001000000000000018a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c8000000000000000000000000000c00089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c0000000000000000000000000000000000000000000000000000000000000004c0000000000000200000000000000000000000035c00000029c00000000000000000104000000000007a0000000000000000240000000000000000000000000000000000000000000000000000000000000000004000003a4000000000000000000000000000dc000000000005780000000000000000006c000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000000007e00000000000000000000000000000000000000000000000000b20000000000000000000000000000000000000000000000039000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033c0000000000000000000000003bc00007080000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000036c0000000000000000000000000000000698000000000000000000000000002dc000000000000000000000000000000000000be0000000000000000000000000000000000000000000000000000000000000000000000000051800000000000000000000007500000000000000000000000008f00000000000000000000000000000000ce000014c00000000000000000000000000000001580000000000000000000000000031c00000000000000000000000000000000000000000000000000000000000000000000000000000026000000000000000000204000000000004200000000000000000000000220000000700000000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061000000000000000000000000000000000000001a4000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6600000000000000000000000000000000380016c0000000000000000000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000cc0000000000000000000000002a800000000000007600000000000000000000000000000000000000000000000000006f00016000000194000000000000000000000000000000015800000000000000026c0000000000000000000000000000000000000000000000000000000000000000000000000000000006c0000000000000000b29e00000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00000000000000000000000000000000000000000000000000000000000000000058000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628a00000000000000000000000000000000000000000000000000000000000000000000000000000004d0000000000000000006c001500000000000000000000000000000000000000000000000000000000000001d4000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000002cc000000000000000000000072800000000000000000000000000000000000000000000000000000000000068000000000001b8000000000000000012000000000000000000000000000000000190000000000000000000000000000005c000000000000000000000000000000000000000000000000000000000000000000007600000000000240000000000000000000a8000000000000000000000000000005a0000000000000000000000000000000000000013200000000000000000000000000023001c4000000000000000000000000000000000000000000000000000000000000000000000000006200000000000000000035000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000392e000000000000000000000000000000000000000000000000000000000000000000680000000000055800000000000000000000000000000000000000000000000000000000ae000000138000000000000000000000000000000000000000000000000027c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000b80006000000000000000000000000000000000000000000000000000000000022c000000000000000000000000000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc00004880000000000000000000000000000000000000000000000000000000000243900000000000000000000000000000000000018c000000000000000000000000000000000000000000000000000000000000000000f00000003a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004600000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000003c00000000000000000013c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000320000000000000000000000000000000025000000000000000000280000000000000000000000000000000010000ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000260000000000000000000000000111400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c00000000000120000000000000000000000000000000000000000000000000028000004c0000000000000000000000000000000000000000000000000000000000 >>> (9*u))%512

end

section

open OMA.S_oeis_a401119

def twentyNormalizeCheck (u : ℕ) : Bool :=
  if twentyChartRestrict u then
    let c := twentyChartNormCode u
    decide (c/20<13 ∧ (2^(c%20)*u)%5115 = twentyProjectedSeed (c/20))
  else true

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem twenty_normalization_table :
    (List.range 5115).all twentyNormalizeCheck = true := by decide +kernel

end

section

open OMA.S_oeis_a401119

theorem twenty_modular_seed {d : ℕ} (h10 : tenGoodBit (d%1023)=true)
    (h4 : d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14) :
    ∃ e∈orbit 20 d, ∃ i<13, e%5115=twentyProjectedSeed i := by
  let u := d%5115
  let c := twentyChartNormCode u
  have hu : u<5115 := Nat.mod_lt _ (by decide)
  have h15 : u%15=d%15 := Nat.ModEq.of_dvd (by decide : 15∣5115) (Nat.mod_modEq d 5115)
  have h1023 : u%1023=d%1023 := Nat.ModEq.of_dvd (by decide : 1023∣5115) (Nat.mod_modEq d 5115)
  have hrestrict : twentyChartRestrict u = true := by
    apply Bool.and_eq_true.mpr
    exact ⟨(congrArg tenGoodBit h1023).trans h10,decide_eq_true_eq.mpr (by simpa only [h15] using h4)⟩
  have h := List.all_eq_true.mp twenty_normalization_table u (List.mem_range.mpr hu)
  simp only [twentyNormalizeCheck,hrestrict,if_true,decide_eq_true_eq] at h
  let k := c%20
  let e := (2^k*d)%1048575
  have he : e∈orbit 20 d := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩
  refine ⟨e,he,c/20,h.1,?_⟩
  calc
    e%5115 = (2^k*d)%5115 := Nat.ModEq.of_dvd (by decide : 5115∣1048575) (Nat.mod_modEq _ _)
    _ = (2^k*u)%5115 := (Nat.mod_modEq d 5115).symm.mul_left _
    _ = twentyProjectedSeed (c/20) := h.2

end

section

open OMA.S_oeis_a401119

def twentyLiftCheck (e c : ℕ) : Bool :=
  if e=983039 ∨ e=1057 ∨ e=370027 ∨ Nat.gcd e 1048575≠1 then true else
  let r := twentyRefExponent (c/20)
  decide (c/20<1299 ∧ e≠0 ∧ r≠0 ∧
    (e=(2^(c%20)*r)%1048575 ∨ (e*r)%1048575=2^(c%20)))

end

section

open OMA.S_oeis_a401119

def twentyLiftWord : ℕ → ℕ
  | 0 => 0x1f9a2a46b6f87b8383648e64d5c632bd1763ee000100a53a277c76008073cc1d8a0f93112d2173e98bf60d8ec0a9c94f472dbdc444f8d61d0050052fa31f72c32b74c01084e6a613d185ba633f744b4c90fdd2ec1514c8d90e3f0d50534426b800057c442fc8744bb7d000a12c523f2a661d07add088450803dca32d0bc520ed95fa42ebd4a04ad8989768bc3da84dd6318137c091f9c4b1bbbefeec373996256585812478c8684fce94e23ad00000adc167cdf9c82f7eded3dc0fee4e51336c555da0c46597f340c65bdd8c9b57b447dae7272a826aa8116a01d25bfa58fd5f4d5e83ac661ee99d14f71429e37104ead45d311f4a04a7095ac00011552ba30eee04b71959d7fe3a8cab09a39114bba17cacf7bcf8e4e076ebb2108f2c1b6a92c87ae1861a86273eb547151fb19f79cd7aa831955ce7f29295439fe1bfafa32b05195d47980ea0001b0910d384b6639c73c5a64930b94c8cfb5a50232332d09b193b06524de4089f4b1459db0ea0156baac1b4ac1205d3229c1c4a0c0c0798000
  | 1 => 0x33d61a34ac64b141e365f3f38f87f487bf74064f74979cec9864ee49465b1ccd4a4883cc6d98ca720babacd046aa197a397b28cb3e37eae018b3c59d96ee0000465a05130a94b53712973a9caabeb7383e662605228d8c5f0ee93f8253bc27a9420bae5c25568985b0bcaab72923faaa4645672a74b78544050aaf6cd799e7a53c060f73fa5bb5d2ffbce20001aa2c0c30b717cdd60f5b8085ec01bc8b958624622f0c1b4748a496c308367382c5a18e547ccacc060d2fba9c154db9b7f138736c4062d508b2c8a19e5c7971c2116dc39b5f0b2a15303f200006365ab396fde9f0a66ca2d6b23dc4b9dc3ad927638512be3564b1719934e4f768e0f91b2727d857bf2935500c0d0884d88a9901e42bda084a81b011c23d05c3e80dcb049b92b641182986b8000a478d825579a1b21f268364ba63c657fa0153202748b4afcb7c6d19fe09e3d4e4cd5b1350a490fa6ee43ccdf64933376b15af178882cb0b489bbae546f6a98f8e0e33815a030ef02be3ac00000b03c3f704441c72471c0838014
  | 2 => 0x5cda000011558841bbe3847528cfa6b1d3a53f841117e9f14af171b40a896393352ce18e20c2d387bf900f16c2aacd8ce133565ea3fd7c0e638607a5c1581bdb534a8105ec024757639c08d13486740001f75603243e55b792272aa651222938b1ce483a6b985260e08bcb9f6eccd2d424386c5c91d1462a1a337b50bff8515649ba37c9715664e245a9df4955adecc13c5356f911293596051252f400031b96f4a535df57c8e0937963c5be459d75bd42a8cff7c8576610d47d4f99ba713fe739c04ebb977f3492c513dab83b12a9fd1ddf18f433c2af41910aa1eba1d0f8456d199756715c2f0520000ae82fa14580ad14100778c9537d9a33dc81d324bc5350782f7bd28c082a3a84d587227155fc118c716aa3559ea9d5c4b05aad1be23061233ab97418867d649dd709867430f17e1ad7ee08c000147d87263a624a178bf001ec00e71ed442261d5a111072476a6848b805d2577001a081601e14309cfeb02de1e44750ceb8130d0da039c0f780ebd205cc170b5ea2b0075e4ab026c8028
  | 3 => 0x4415a8d68ac4624e392005377053fcb1cab4098551223d734bb1f2118d1d64826b60e9ae66c51150000c87199cab45a53d057569686ddad9f82049218e1d33d9302a68422826f619249f00c9b1ac52f6d61ea0c26a3195c68dcb3fe654fc2ac842262fd7de6621636a9fd79866c174a674ebfb38c00006fc2ea3701966aab8fc4db776e9468a600671305a3d08b5e33158cdac414eb2d5f93e910e3c16bdeb5771d3efa89cb85a6a96a270f849fe691ab481d12dbc267f56b78d5179bcf147783e4000417d53c57dfc51fd4fec5b381c9f5b5cdbb7e2b35245fdd1f2a17676df4858888ea178ac19e24ac5c1501245c6daf8a86f471dfffc97daf1552a98de12ad8378b60117854cb15e87508f748000a4906a7dac3b9071d700574de99c32c14a0ef8732e238a03b7be5803e03b97a23c2d54b89ee55818aac467b50e05196a0498058f4a6bb4d544010458332c476ce25875167d487cd5b9163c000040fc14d04d86f92af14e6b25c85a2b0cec56598f93de249f85dd0f1b1c9a4b00048003c
  | 4 => 0x3cd69748ae18d30418f20f43a916b641a82e5cf31c684e0c0c1d6740508313f39a8604716249347c2330f90e2eabf95b238cc4ca4d7a59acc0000ae380a09fe7524ed4c5e030abcdf7e31a8197887103f6efa2b08a4e50e7d76d403655c42c5a5f192536dfa2b766bcccea058a53e521a93103e5f13247d845cea9736416bb8ab9d7c52aec800035f876514ae5b56dfc23bc14975cbd644f728515bd1ab84a6a832a0d69b9ca0c3edb751ae21d9ffade748bd2a9c8937d90d5bd52b9c0b14ef078530158b31121833adbb63e91988dfe1acc80009246b8f29c4a67eba442d42bad337517f4c2ee7e2606417ca14ec648dcc181b7651a746a37f0f1a4e8e1ffa8e847218a029de4011a875073a37ec9146db70195b3336cc6c747894fad1c960001562efd0968a6ca2ebdd93981741e6430ec5e705ad5bf4755dc2513d01d943a2e4ef03f77214d9fce75138c3c0676b668e977d4162aaa62f6b11c026672f1e46909e01af2cf102a2d5319ce0001310a6b920847458b68a2c403784b502768050
  | 5 => 0x62d00f88a1b00004e14a10f6ff1af0d861bf1ebe51685636658422889187174f1378e7e297e5c698638706c3cd2c5db70784b536387e5b72f7c60b8dc2d157b2ce0986e5f3872a9919c9be33cdb6369a7d50b00007f9f23f585337be563c2d99f1b36c1233a46f0a33962f85fa36c27be857f7efb616084617d627bc0432853d54fab377dbe451dec9aa074b85b88de6e1c845e2dd7159677128dda14ec8233000045c64d12af497295b18ddb3177ae0f490d335c8bb3b1a007d53589e5153e8d12d10996c19731c328b851ecbb6f028537f4e355c38bad20b7637575974f9a6d5362d41257d421e3e0a1af72000068ea9b00b76f47e6658606afdc6e35aa15c497857813564664553d482cf25af487a4069354d4212e7a9d846de1b071cd264a6f3dc21700c22c243f4d2d90ca018e281dde370b25840cb97c0001dbc4a3e112d1e5854b723cda367f32c081f2078e602a9ca556cb39ee3008fee2b274f2de50933241a5393107a40bc0304775531a8a8720acc1c0b72a1b107864ba02808064
  | 6 => 0x5c6dc51e7b36a725d4a86e4bf58c52382b733cef58a0a618276f18ba53bdcdd789f4f57ed885f465c8aed6234cace992938c72f2c4c82400b27e4d45e1f6ca532856dd3a466750000026f8e426240288657e29a0b86c27e3da0b144856b42e8a1255b352ab53149640d3396270078287f8214952d15f4936223e9b16619db8a984778a93bc909b6215747593c07b082701afac7a80002561c4451ecc1ac429e40ba5faecc0cb10bdb37a6c88b19bc67f91cd1489953c7ff6d60d5499c47158ec8e2decd5311a6b4139389cf1e953f8d51a11adb358c2c073285e1760d56f65e7d100009dfc0bda5355ce985769bcc706d5b76502934a869dca14b0984d7008bdc05dfc85a9b9ad61373a6484823f03902cc43fed2f706c51f723bacf4295748b4c529109564d65edee30da33a4ec0000e2a629a10ba0c3728bdc3c886365c7124165a88bb43374fce73095d566ac376437e279506ec902230ac203502d61c034599d622b69ee11384b28325420a1324b2fdc948c210b7ca2d80edc000028a8078
  | 7 => 0x391a3eef52ed417aed2a4cf81613199d5561633fe63178139409107aca7dcd5e37f301bcf08e27464d310165f4ad616aba169ed4a632b24a23e90e858000873a4b520d654915b362995c253b342e4d64fb06f0c8394015da96fd15bd572c2f7a955e43dc216650e37baa4557755129e4fe0e99a5e8b109cc59edaf2f4ec1e675fbaaef75b86c5ccd7300014e05bf6aad26d3f641e0eb1a5c5c602c1a4ef366e279903a40b84bb06bd977c002853931805132d5d3b1188046d6ad55d9c6f15de83faf04e0c40f0ef88cbbbc444ba658f6c9d4b6e991020002e65b972ba6c99dadb745ff55f97ecee18ad70212d067474c81c881df24c4253019d2d1430e53010cc8267a82cce4301288b9c95266751de46dded9f5bfe13f98acaebb5b251cfa39608e700000ed266df3a3db2db6d05877506d359a385804cafae93d0ea80aac8d76abc8bef7264414827fc9183c2e7cf66988cf5486e22314723ec416894875e5a9f62058f3f10b71cb3c19f70f90ecf800020d43cc81f69d1e019a4c4029480a0
  | 8 => 0x583d7745263af84c83da8f4ca4453061c45a872c7dd82409ac7dd5d35cf929c61b8e18c625948f663d920a27a4af557f79954d19858c27f2600012d1dd6077b085318a72a037be1219db0cbf6888bd3150a4a31a4711ea676177413a514a36aa90c4c1e92be8a9e9cccadea0543ddf19e5eadafb51d64c745e8436cb57372ad8d4b6f274c9c0000994aa2e6fd16dada5b756e761a55f57bf1cf732cdd9d63af6a5f6ad8a714e08055c27497861e5369e0052c60905983a5c4eed59987b516f68dbe03f176805f0c3cdd1364c3a514907a7b7000033ea600612c195d7adb2efe5f91c818a9f402c507918e89f8fa648a0bd104f41628dc16a85d9f1d69bd394aa4021a0c14e8ca8740001758c2a2d09a904c08fe1ae8b39dc9bc31a9bb115180001876efe4a1ce949c88a986413683118806e32abe51843407d871759584a672e00f5d960372b54472846c3b3109a8605a831f1f5d75775007c24682b4f5fe5e6eacf63f2394c53f44b640dc800013428bad1dea7f04b9aa31407ae4d302b280dc
  | 9 => 0x4e266976a508d6785e3aae66d55065566d7dab670c2e98000123424bcd75094452946bfda4509597e2000023eb1b1432fcd27e8eb096ead0c2495a6fe574ad231fae40c9b2981a269be3cb9abc889947397750983ba155a6e7553f2c204c40a9f2f2961b6c6257e21648004db223b23dd9b3e12245adc0001ac068e825ca75334b532fc227530dd0bb763955d44c284d5525f1fd0efcbd478f9ca5e982212a88fc36a908573495113efb5eb37a9762f674b3dfab87d681ae337561b9dff19c67916d540000036124f547a9b53846c8459f9023a8926eeaa04829ad5526a134cd7147c12f62f4ddf2f34ca5862c4c0b5cbf46820759f9cc5298d88a0f516964dc2e47480750da112a834da9b6ee155d0600015ace85cb8ee9dacd339c7920ce0facd1c1d543f4252386cbe40bb3aa35eaa59eb5ad9bd845c23c14903f1411ff3b78694a98b7305389a3cadb653c7e98759d534825dc4503049c3f590bc20001e96b4e1421d042582228f71a471080d843b10214cc490bcc97a303a050002e481a4
  | 10 => 0x7004254575d77f0869733c958e12518a894d4ca0e779027c96501afe7d527bc350315fe3499a11be8ce7846bb99ce56950b270bb121a8b4d54cc0003dc4b2f6d5c6e79e51144c96cde2942a814f02cbdf0c90de3bab42e4a78719c02888432a24634290d6332288b4a4e8c631885ede9a24640cf2a3920a3d9d59b77a26516af7d8c4e20b0b31000066cd5715b978629c99d7951a000078ac134d0f0f31562c5f70d8c88738b34b217baee3fafde2ae0e305e30495b0efcdc9d639838c1a8e9bc59163d5d68bb36268689ed761096c324f5d8700000ee11974a78fc51b92c0c1ee13fc82c0df9ff4ba428e70b1ecbfcdc9b0a4f4fc526d1203681c64e8b85e35830dae9d278b14b0504c3fe5c35847ea1ea8b6281f08b15f8f287c108214676a80002621437a9bba886f28dcaad9cd788ca27521626021802ca980dff435337adde32cbf8f532c10ffbdbb53cfe9c858ed0fc34cb6b93c340d4e083e270d522b25ee70330a587a98ab55b42498000029093efac4e01a664f01db2505017301e0
  | 11 => 0x11b44ecaa20e32300009b3ccf0d7f7a1e0ab54f9dda22033074a66491e44af8cbfccba15ce198d18dd91df2682b2c5b253597e8b214863202f020c5b4314c577704f2152ca98a415016dddcad07c13808f0dd0d8c00010472136428e5e844419d4b378522a6864cd204347356e1a5546023eac7816bb1250209d1eff66259a0c1499eb64036795da34c00357b5df906656488a005cd65d7c2b0812499929546741e000286fd0608bd2cb36e49b19678954bdc1129459477ac5a42609e771ade0d88cd258dd7e161da26e083a008c5646179015eea28295eaf1d5319c78b9038b3b55520e528a6a2a03b6e8e38808c00028c88b15290664c11e74ba51a99ebfd06ac33188017d5922bc4baf764b52a4fcc2b360bcf4a374460652a1995198518ee9894263544a68b75693838756463448e3550ffdcb595ef6d1539d8000b01a20404739123855746c087246c110e09d759015daa93837840c09dac8252c591923f467d4fa2bd9c200b43c5b9311c020f24be3f4a17e832197ca04a450a01870000
  | _ => 0x44a4c2bac812142248065468fa2e5ae40c4520ea30871167cb489785acc6cda400011930f4f18b0348d4baea06b8ddb90e08b579c4776b5cd598e57ddc1782926aad78f4c6c8b1986c2ff663babc7963971052ff3b0576489ce7c54a649c5639f3dc6a0500b8f27130d925b022000139d8762083864788a7942e0e5243f10c7a1e22bd91b997b1bb6c0c0145797c710154af14169443c9c531a3579524d23c511b6fbfe7ab98130930b2a656951b27891146832e9e6b4fa2a338000202f1f1789693aa832a344d75faad83a57225f3cdc9463028664b17001fedda0320b7fe61355b41245f6b3b15bc782868f292505294847bb2f834be800004ba8de14128642c5184dd3a86f8000741ecaf68a2e1968d835552dddc2b710ed3289e0925060755809e98cca7c5f56b73618b33c78e3412e4b4e9fa92c90f2062f0ccfd687c358c8db070843fec651a2556400c86ba366dec1260000365a33cda3628c2f5fdcd5031023cf4191964c4763344cd153b0bbec08c8c5c4c26a4b8101c5500348835c

end

section

open OMA.S_oeis_a401119

def twentyLiftCode (i j : ℕ) : ℕ := (twentyLiftWord i >>> (15*j))%32768

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem twenty_lift_table :
    (List.range 13).all (fun i => (List.range 205).all (fun j =>
      twentyLiftCheck (twentyProjectedSeed i+5115*j) (twentyLiftCode i j))) = true := by decide +kernel

end

section

open OMA.S_oeis_a401119

theorem twenty_lift_alternatives {e i : ℕ} (he : e<1048575) (hi : i<13)
    (hr : e%5115=twentyProjectedSeed i) (hc : Nat.gcd e 1048575=1) :
    twentyPositiveLift e ∨ ∃ v<1299, ∃ k<20, e≠0 ∧ twentyRefExponent v≠0 ∧
      (e=(2^k*twentyRefExponent v)%1048575 ∨ (e*twentyRefExponent v)%1048575=2^k) := by
  by_cases hp : e=983039 ∨ e=1057 ∨ e=370027
  · exact Or.inl hp
  right
  have h := List.all_eq_true.mp (List.all_eq_true.mp twenty_lift_table i
    (List.mem_range.mpr hi)) (e/5115) (List.mem_range.mpr (by omega))
  change twentyLiftCheck (twentyProjectedSeed i+5115*(e/5115)) (twentyLiftCode i (e/5115))=true at h
  rw [← hr,Nat.mod_add_div] at h
  have hx : ¬(e=983039 ∨ e=1057 ∨ e=370027 ∨ Nat.gcd e 1048575≠1) := by tauto
  simp only [twentyLiftCheck,if_neg hx,decide_eq_true_eq] at h
  exact ⟨_,h.1,_,Nat.mod_lt _ (by decide),h.2⟩

end

section

open OMA.S_oeis_a401119

theorem twenty_normalized_lift_coverage {d : ℕ} (h10 : tenGoodBit (d%1023)=true)
    (h4 : d%15=7 ∨ d%15=11 ∨ d%15=13 ∨ d%15=14) (hc : Nat.gcd d 1048575=1) :
    ∃ e∈orbit 20 d, twentyPositiveLift e ∨ ∃ v<1299, ∃ k<20, e≠0 ∧ twentyRefExponent v≠0 ∧
      (e=(2^k*twentyRefExponent v)%1048575 ∨ (e*twentyRefExponent v)%1048575=2^k) := by
  obtain ⟨e,he,i,hi,hr⟩ := twenty_modular_seed h10 h4
  obtain ⟨s,_,hs⟩ := Finset.mem_image.mp he
  have heq : e=(2^s*d)%1048575 := hs.symm
  have hh : Nat.Coprime (2^s*d) 1048575 :=
    Nat.coprime_mul_iff_left.mpr ⟨(show Nat.Coprime 2 1048575 from by decide).pow_left s,hc⟩
  have hc' : Nat.gcd e 1048575=1 := by
    rw [heq]
    exact (Nat.mod_modEq _ _).gcd_eq.trans hh
  have heM : e<1048575 := heq.trans_lt (Nat.mod_lt _ (by decide))
  exact ⟨e,he,twenty_lift_alternatives heM hi hr hc'⟩

end

end MathFleet.W23.A401119
