import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Joint120CertificatesA
import FleetResearch.W23.A401119.Joint120CertificatesB
import FleetResearch.W23.A401119.Joint120Projection
import Mathlib

/-! Joint degree-20 and degree-24 pointwise projection for A401119. Degree-24 rows were recorded by the earlier w10 computation. Numerical counts were previously tabulated by Sajid Khan Hussain and Sean A. Irvine. Each arithmetic certificate here is pure; each dependency is an ordinary Lean declaration. -/

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem joint24_three_segment_packet_4 :
    ((archived24Failures.drop 274).take 29).all archived24RowCheck = true ∧
    ((archived24Failures.drop 303).take 29).all archived24RowCheck = true ∧
    ((archived24Failures.drop 332).take 28).all archived24RowCheck = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_341 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^341+x^341=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 4082)^1=V 4082 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 4082 4082 4082 2129 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 4082 2129 2129 3326 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_5 := phi13_pow_step ι ζ hζ 4082 3326 4082 372 4 1 p0_4 p0_1 (by decide +kernel)
  have p0_10 := phi13_pow_step ι ζ hζ 4082 372 372 2791 5 5 p0_5 p0_5 (by decide +kernel)
  have p0_20 := phi13_pow_step ι ζ hζ 4082 2791 2791 2504 10 10 p0_10 p0_10 (by decide +kernel)
  have p0_21 := phi13_pow_step ι ζ hζ 4082 2504 4082 1103 20 1 p0_20 p0_1 (by decide +kernel)
  have p0_42 := phi13_pow_step ι ζ hζ 4082 1103 1103 3882 21 21 p0_21 p0_21 (by decide +kernel)
  have p0_84 := phi13_pow_step ι ζ hζ 4082 3882 3882 1772 42 42 p0_42 p0_42 (by decide +kernel)
  have p0_85 := phi13_pow_step ι ζ hζ 4082 1772 4082 2379 84 1 p0_84 p0_1 (by decide +kernel)
  have p0_170 := phi13_pow_step ι ζ hζ 4082 2379 2379 3506 85 85 p0_85 p0_85 (by decide +kernel)
  have p0_340 := phi13_pow_step ι ζ hζ 4082 3506 3506 1934 170 170 p0_170 p0_170 (by decide +kernel)
  have p0_341 := phi13_pow_step ι ζ hζ 4082 1934 4082 1536 340 1 p0_340 p0_1 (by decide +kernel)
  have p1_1 : (V 4083)^1=V 4083 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 4083 4083 4083 2128 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 4083 2128 2128 3327 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_5 := phi13_pow_step ι ζ hζ 4083 3327 4083 633 4 1 p1_4 p1_1 (by decide +kernel)
  have p1_10 := phi13_pow_step ι ζ hζ 4083 633 633 2718 5 5 p1_5 p1_5 (by decide +kernel)
  have p1_20 := phi13_pow_step ι ζ hζ 4083 2718 2718 886 10 10 p1_10 p1_10 (by decide +kernel)
  have p1_21 := phi13_pow_step ι ζ hζ 4083 886 4083 2092 20 1 p1_20 p1_1 (by decide +kernel)
  have p1_42 := phi13_pow_step ι ζ hζ 4083 2092 2092 1616 21 21 p1_21 p1_21 (by decide +kernel)
  have p1_84 := phi13_pow_step ι ζ hζ 4083 1616 1616 3679 42 42 p1_42 p1_42 (by decide +kernel)
  have p1_85 := phi13_pow_step ι ζ hζ 4083 3679 4083 854 84 1 p1_84 p1_1 (by decide +kernel)
  have p1_170 := phi13_pow_step ι ζ hζ 4083 854 854 3779 85 85 p1_85 p1_85 (by decide +kernel)
  have p1_340 := phi13_pow_step ι ζ hζ 4083 3779 3779 3416 170 170 p1_170 p1_170 (by decide +kernel)
  have p1_341 := phi13_pow_step ι ζ hζ 4083 3416 4083 1777 340 1 p1_340 p1_1 (by decide +kernel)
  have p2_1 : (V 2926)^1=V 2926 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 2926 2926 2926 2435 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 2926 2435 2435 527 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_5 := phi13_pow_step ι ζ hζ 2926 527 2926 2096 4 1 p2_4 p2_1 (by decide +kernel)
  have p2_10 := phi13_pow_step ι ζ hζ 2926 2096 2096 1792 5 5 p2_5 p2_5 (by decide +kernel)
  have p2_20 := phi13_pow_step ι ζ hζ 2926 1792 1792 168 10 10 p2_10 p2_10 (by decide +kernel)
  have p2_21 := phi13_pow_step ι ζ hζ 2926 168 2926 404 20 1 p2_20 p2_1 (by decide +kernel)
  have p2_42 := phi13_pow_step ι ζ hζ 2926 404 404 282 21 21 p2_21 p2_21 (by decide +kernel)
  have p2_84 := phi13_pow_step ι ζ hζ 2926 282 282 332 42 42 p2_42 p2_42 (by decide +kernel)
  have p2_85 := phi13_pow_step ι ζ hζ 2926 332 2926 774 84 1 p2_84 p2_1 (by decide +kernel)
  have p2_170 := phi13_pow_step ι ζ hζ 2926 774 774 60 85 85 p2_85 p2_85 (by decide +kernel)
  have p2_340 := phi13_pow_step ι ζ hζ 2926 60 60 1360 170 170 p2_170 p2_170 (by decide +kernel)
  have p2_341 := phi13_pow_step ι ζ hζ 2926 1360 2926 1466 340 1 p2_340 p2_1 (by decide +kernel)
  have p3_1 : (V 2927)^1=V 2927 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 2927 2927 2927 2434 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 2927 2434 2434 526 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_5 := phi13_pow_step ι ζ hζ 2927 526 2927 336 4 1 p3_4 p3_1 (by decide +kernel)
  have p3_10 := phi13_pow_step ι ζ hζ 2927 336 336 3831 5 5 p3_5 p3_5 (by decide +kernel)
  have p3_20 := phi13_pow_step ι ζ hζ 2927 3831 3831 2120 10 10 p3_10 p3_10 (by decide +kernel)
  have p3_21 := phi13_pow_step ι ζ hζ 2927 2120 2927 1416 20 1 p3_20 p3_1 (by decide +kernel)
  have p3_42 := phi13_pow_step ι ζ hζ 2927 1416 1416 202 21 21 p3_21 p3_21 (by decide +kernel)
  have p3_84 := phi13_pow_step ι ζ hζ 2927 202 202 4025 42 42 p3_42 p3_42 (by decide +kernel)
  have p3_85 := phi13_pow_step ι ζ hζ 2927 4025 2927 2813 84 1 p3_84 p3_1 (by decide +kernel)
  have p3_170 := phi13_pow_step ι ζ hζ 2927 2813 2813 2188 85 85 p3_85 p3_85 (by decide +kernel)
  have p3_340 := phi13_pow_step ι ζ hζ 2927 2188 2188 594 170 170 p3_170 p3_170 (by decide +kernel)
  have p3_341 := phi13_pow_step ι ζ hζ 2927 594 2927 1355 340 1 p3_340 p3_1 (by decide +kernel)
  have p4_1 : (V 118)^1=V 118 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 118 118 118 2795 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 118 2795 2795 2456 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_5 := phi13_pow_step ι ζ hζ 118 2456 118 1584 4 1 p4_4 p4_1 (by decide +kernel)
  have p4_10 := phi13_pow_step ι ζ hζ 118 1584 1584 1440 5 5 p4_5 p4_5 (by decide +kernel)
  have p4_20 := phi13_pow_step ι ζ hζ 118 1440 1440 1162 10 10 p4_10 p4_10 (by decide +kernel)
  have p4_21 := phi13_pow_step ι ζ hζ 118 1162 118 83 20 1 p4_20 p4_1 (by decide +kernel)
  have p4_42 := phi13_pow_step ι ζ hζ 118 83 83 3834 21 21 p4_21 p4_21 (by decide +kernel)
  have p4_84 := phi13_pow_step ι ζ hζ 118 3834 3834 2073 42 42 p4_42 p4_42 (by decide +kernel)
  have p4_85 := phi13_pow_step ι ζ hζ 118 2073 118 2884 84 1 p4_84 p4_1 (by decide +kernel)
  have p4_170 := phi13_pow_step ι ζ hζ 118 2884 2884 3527 85 85 p4_85 p4_85 (by decide +kernel)
  have p4_340 := phi13_pow_step ι ζ hζ 118 3527 3527 3424 170 170 p4_170 p4_170 (by decide +kernel)
  have p4_341 := phi13_pow_step ι ζ hζ 118 3424 118 3408 340 1 p4_340 p4_1 (by decide +kernel)
  have p5_1 : (V 119)^1=V 119 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 119 119 119 2794 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 119 2794 2794 2457 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_5 := phi13_pow_step ι ζ hζ 119 2457 119 4063 4 1 p5_4 p5_1 (by decide +kernel)
  have p5_10 := phi13_pow_step ι ζ hζ 119 4063 4063 3072 5 5 p5_5 p5_5 (by decide +kernel)
  have p5_20 := phi13_pow_step ι ζ hζ 119 3072 3072 640 10 10 p5_10 p5_10 (by decide +kernel)
  have p5_21 := phi13_pow_step ι ζ hζ 119 640 119 2681 20 1 p5_20 p5_1 (by decide +kernel)
  have p5_42 := phi13_pow_step ι ζ hζ 119 2681 2681 2206 21 21 p5_21 p5_21 (by decide +kernel)
  have p5_84 := phi13_pow_step ι ζ hζ 119 2206 2206 854 42 42 p5_42 p5_42 (by decide +kernel)
  have p5_85 := phi13_pow_step ι ζ hζ 119 854 119 646 84 1 p5_84 p5_1 (by decide +kernel)
  have p5_170 := phi13_pow_step ι ζ hζ 119 646 646 54 85 85 p5_85 p5_85 (by decide +kernel)
  have p5_340 := phi13_pow_step ι ζ hζ 119 54 54 1300 170 170 p5_170 p5_170 (by decide +kernel)
  have p5_341 := phi13_pow_step ι ζ hζ 119 1300 119 3489 340 1 p5_340 p5_1 (by decide +kernel)
  have a0 : V 4082+1=V 4083 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 4082 1 4083 (by decide +kernel)
  have d0 : (V 4082+1)^341+(V 4082)^341=V 241 := by
    rw [a0]
    change (phi13WordVal ι ζ 4083)^341+(phi13WordVal ι ζ 4082)^341=phi13WordVal ι ζ 241
    rw [p1_341,p0_341]
    exact phi13_add_words ι ζ 1777 1536 241 (by decide +kernel)
  have d1 : (V 4083+1)^341+(V 4083)^341=V 241 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 2926+1=V 2927 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2926 1 2927 (by decide +kernel)
  have d2 : (V 2926+1)^341+(V 2926)^341=V 241 := by
    rw [a2]
    change (phi13WordVal ι ζ 2927)^341+(phi13WordVal ι ζ 2926)^341=phi13WordVal ι ζ 241
    rw [p3_341,p2_341]
    exact phi13_add_words ι ζ 1355 1466 241 (by decide +kernel)
  have d3 : (V 2927+1)^341+(V 2927)^341=V 241 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 118+1=V 119 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 118 1 119 (by decide +kernel)
  have d4 : (V 118+1)^341+(V 118)^341=V 241 := by
    rw [a4]
    change (phi13WordVal ι ζ 119)^341+(phi13WordVal ι ζ 118)^341=phi13WordVal ι ζ 241
    rw [p5_341,p4_341]
    exact phi13_add_words ι ζ 3489 3408 241 (by decide +kernel)
  have d5 : (V 119+1)^341+(V 119)^341=V 241 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 4082,V 4083,V 2926,V 2927,V 118,V 119]
  have hmem (i : Fin 6) : (f i+1)^341+(f i)^341=V 241 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 4083 4082 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 2926 4082 1180 3047 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 2926 4083 1181 919 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 2927 4082 1181 919 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 2927 4083 1180 3047 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 2927 2926 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 118 4082 3972 2740 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 118 4083 3973 769 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 118 2926 2840 1807 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 118 2927 2841 577 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 119 4082 3973 769 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 119 4083 3972 2740 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 119 2926 2841 577 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 119 2927 2840 1807 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 119 118 1 1 (by decide +kernel) (by decide +kernel)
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
  exact ⟨V 241,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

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

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_367 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^367+x^367)^16 = (x+1)^367+x^367 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 190+1 = V 191 := by
    rw [← hone]
    exact phi13_add_words ι ζ 190 1 191 (by decide +kernel)
  have p190_1 : (V 190) ^ 1 = V 190 := pow_one _
  have p190_2 : (V 190) ^ 2 = V 1366 := descent_word_chain ι hζ 1366 p190_1 p190_1 (by decide +kernel)
  have p190_4 : (V 190) ^ 4 = V 3683 := descent_word_chain ι hζ 3683 p190_2 p190_2 (by decide +kernel)
  have p190_5 : (V 190) ^ 5 = V 3504 := descent_word_chain ι hζ 3504 p190_4 p190_1 (by decide +kernel)
  have p190_10 : (V 190) ^ 10 = V 1930 := descent_word_chain ι hζ 1930 p190_5 p190_5 (by decide +kernel)
  have p190_11 : (V 190) ^ 11 = V 407 := descent_word_chain ι hζ 407 p190_10 p190_1 (by decide +kernel)
  have p190_22 : (V 190) ^ 22 = V 287 := descent_word_chain ι hζ 287 p190_11 p190_11 (by decide +kernel)
  have p190_44 : (V 190) ^ 44 = V 349 := descent_word_chain ι hζ 349 p190_22 p190_22 (by decide +kernel)
  have p190_45 : (V 190) ^ 45 = V 557 := descent_word_chain ι hζ 557 p190_44 p190_1 (by decide +kernel)
  have p190_90 : (V 190) ^ 90 = V 1137 := descent_word_chain ι hζ 1137 p190_45 p190_45 (by decide +kernel)
  have p190_91 : (V 190) ^ 91 = V 2824 := descent_word_chain ι hζ 2824 p190_90 p190_1 (by decide +kernel)
  have p190_182 : (V 190) ^ 182 = V 616 := descent_word_chain ι hζ 616 p190_91 p190_91 (by decide +kernel)
  have p190_183 : (V 190) ^ 183 = V 442 := descent_word_chain ι hζ 442 p190_182 p190_1 (by decide +kernel)
  have p190_366 : (V 190) ^ 366 = V 1358 := descent_word_chain ι hζ 1358 p190_183 p190_183 (by decide +kernel)
  have p190_367 : (V 190) ^ 367 = V 4071 := descent_word_chain ι hζ 4071 p190_366 p190_1 (by decide +kernel)
  have p191_1 : (V 191) ^ 1 = V 191 := pow_one _
  have p191_2 : (V 191) ^ 2 = V 1367 := descent_word_chain ι hζ 1367 p191_1 p191_1 (by decide +kernel)
  have p191_4 : (V 191) ^ 4 = V 3682 := descent_word_chain ι hζ 3682 p191_2 p191_2 (by decide +kernel)
  have p191_5 : (V 191) ^ 5 = V 876 := descent_word_chain ι hζ 876 p191_4 p191_1 (by decide +kernel)
  have p191_10 : (V 191) ^ 10 = V 2951 := descent_word_chain ι hζ 2951 p191_5 p191_5 (by decide +kernel)
  have p191_11 : (V 191) ^ 11 = V 1438 := descent_word_chain ι hζ 1438 p191_10 p191_1 (by decide +kernel)
  have p191_22 : (V 191) ^ 22 = V 478 := descent_word_chain ι hζ 478 p191_11 p191_11 (by decide +kernel)
  have p191_44 : (V 191) ^ 44 = V 3745 := descent_word_chain ι hζ 3745 p191_22 p191_22 (by decide +kernel)
  have p191_45 : (V 191) ^ 45 = V 3345 := descent_word_chain ι hζ 3345 p191_44 p191_1 (by decide +kernel)
  have p191_90 : (V 191) ^ 90 = V 905 := descent_word_chain ι hζ 905 p191_45 p191_45 (by decide +kernel)
  have p191_91 : (V 191) ^ 91 = V 1076 := descent_word_chain ι hζ 1076 p191_90 p191_1 (by decide +kernel)
  have p191_182 : (V 191) ^ 182 = V 1424 := descent_word_chain ι hζ 1424 p191_91 p191_91 (by decide +kernel)
  have p191_183 : (V 191) ^ 183 = V 2207 := descent_word_chain ι hζ 2207 p191_182 p191_1 (by decide +kernel)
  have p191_366 : (V 191) ^ 366 = V 855 := descent_word_chain ι hζ 855 p191_183 p191_183 (by decide +kernel)
  have p191_367 : (V 191) ^ 367 = V 1538 := descent_word_chain ι hζ 1538 p191_366 p191_1 (by decide +kernel)
  have p190_8 : (V 190) ^ 8 = V 2394 := descent_word_chain ι hζ 2394 p190_4 p190_4 (by decide +kernel)
  have p190_16 : (V 190) ^ 16 = V 3251 := descent_word_chain ι hζ 3251 p190_8 p190_8 (by decide +kernel)
  have p2533_1 : (V 2533) ^ 1 = V 2533 := pow_one _
  have p2533_2 : (V 2533) ^ 2 = V 2532 := descent_word_chain ι hζ 2532 p2533_1 p2533_1 (by decide +kernel)
  have p2533_4 : (V 2533) ^ 4 = V 2533 := descent_word_chain ι hζ 2533 p2533_2 p2533_2 (by decide +kernel)
  have p2533_8 : (V 2533) ^ 8 = V 2532 := descent_word_chain ι hζ 2532 p2533_4 p2533_4 (by decide +kernel)
  have p2533_16 : (V 2533) ^ 16 = V 2533 := descent_word_chain ι hζ 2533 p2533_8 p2533_8 (by decide +kernel)
  have hD : (V 190+1)^367 + (V 190)^367 = V 2533 := by
    rw [hp,p191_367,p190_367]
    exact phi13_add_words ι ζ 1538 4071 2533 (by decide +kernel)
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
    exact p2533_16

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_397 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^397+x^397)^16 = (x+1)^397+x^397 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 832+1 = V 833 := by
    rw [← hone]
    exact phi13_add_words ι ζ 832 1 833 (by decide +kernel)
  have p832_1 : (V 832) ^ 1 = V 832 := pow_one _
  have p832_2 : (V 832) ^ 2 = V 4055 := descent_word_chain ι hζ 4055 p832_1 p832_1 (by decide +kernel)
  have p832_3 : (V 832) ^ 3 = V 3164 := descent_word_chain ι hζ 3164 p832_2 p832_1 (by decide +kernel)
  have p832_6 : (V 832) ^ 6 = V 3119 := descent_word_chain ι hζ 3119 p832_3 p832_3 (by decide +kernel)
  have p832_12 : (V 832) ^ 12 = V 1749 := descent_word_chain ι hζ 1749 p832_6 p832_6 (by decide +kernel)
  have p832_24 : (V 832) ^ 24 = V 3660 := descent_word_chain ι hζ 3660 p832_12 p832_12 (by decide +kernel)
  have p832_48 : (V 832) ^ 48 = V 3343 := descent_word_chain ι hζ 3343 p832_24 p832_24 (by decide +kernel)
  have p832_49 : (V 832) ^ 49 = V 3485 := descent_word_chain ι hζ 3485 p832_48 p832_1 (by decide +kernel)
  have p832_98 : (V 832) ^ 98 = V 987 := descent_word_chain ι hζ 987 p832_49 p832_49 (by decide +kernel)
  have p832_99 : (V 832) ^ 99 = V 1051 := descent_word_chain ι hζ 1051 p832_98 p832_1 (by decide +kernel)
  have p832_198 : (V 832) ^ 198 = V 453 := descent_word_chain ι hζ 453 p832_99 p832_99 (by decide +kernel)
  have p832_396 : (V 832) ^ 396 = V 4068 := descent_word_chain ι hζ 4068 p832_198 p832_198 (by decide +kernel)
  have p832_397 : (V 832) ^ 397 = V 2657 := descent_word_chain ι hζ 2657 p832_396 p832_1 (by decide +kernel)
  have p833_1 : (V 833) ^ 1 = V 833 := pow_one _
  have p833_2 : (V 833) ^ 2 = V 4054 := descent_word_chain ι hζ 4054 p833_1 p833_1 (by decide +kernel)
  have p833_3 : (V 833) ^ 3 = V 202 := descent_word_chain ι hζ 202 p833_2 p833_1 (by decide +kernel)
  have p833_6 : (V 833) ^ 6 = V 4025 := descent_word_chain ι hζ 4025 p833_3 p833_3 (by decide +kernel)
  have p833_12 : (V 833) ^ 12 = V 2027 := descent_word_chain ι hζ 2027 p833_6 p833_6 (by decide +kernel)
  have p833_24 : (V 833) ^ 24 = V 2832 := descent_word_chain ι hζ 2832 p833_12 p833_12 (by decide +kernel)
  have p833_48 : (V 833) ^ 48 = V 808 := descent_word_chain ι hζ 808 p833_24 p833_24 (by decide +kernel)
  have p833_49 : (V 833) ^ 49 = V 3834 := descent_word_chain ι hζ 3834 p833_48 p833_1 (by decide +kernel)
  have p833_98 : (V 833) ^ 98 = V 2073 := descent_word_chain ι hζ 2073 p833_49 p833_49 (by decide +kernel)
  have p833_99 : (V 833) ^ 99 = V 1416 := descent_word_chain ι hζ 1416 p833_98 p833_1 (by decide +kernel)
  have p833_198 : (V 833) ^ 198 = V 202 := descent_word_chain ι hζ 202 p833_99 p833_99 (by decide +kernel)
  have p833_396 : (V 833) ^ 396 = V 4025 := descent_word_chain ι hζ 4025 p833_198 p833_198 (by decide +kernel)
  have p833_397 : (V 833) ^ 397 = V 2656 := descent_word_chain ι hζ 2656 p833_396 p833_1 (by decide +kernel)
  have p832_4 : (V 832) ^ 4 = V 3136 := descent_word_chain ι hζ 3136 p832_2 p832_2 (by decide +kernel)
  have p832_8 : (V 832) ^ 8 = V 3455 := descent_word_chain ι hζ 3455 p832_4 p832_4 (by decide +kernel)
  have p832_16 : (V 832) ^ 16 = V 2082 := descent_word_chain ι hζ 2082 p832_8 p832_8 (by decide +kernel)
  have hD : (V 832+1)^397 + (V 832)^397 = V 1 := by
    rw [hp,p833_397,p832_397]
    exact phi13_add_words ι ζ 2656 2657 1 (by decide +kernel)
  refine ⟨V 832,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 2082 832 2914 (by decide +kernel)
    change V 2082 + V 832 = V 2914 at hz
    rw [← p832_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 2914 3966 1 (by decide +kernel)
    change V 2914 * V 3966 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    rw [hone,one_pow]

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_671 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^671+x^671)^16 = (x+1)^671+x^671 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 3608+1 = V 3609 := by
    rw [← hone]
    exact phi13_add_words ι ζ 3608 1 3609 (by decide +kernel)
  have p3608_1 : (V 3608) ^ 1 = V 3608 := pow_one _
  have p3608_2 : (V 3608) ^ 2 = V 992 := descent_word_chain ι hζ 992 p3608_1 p3608_1 (by decide +kernel)
  have p3608_4 : (V 3608) ^ 4 = V 3029 := descent_word_chain ι hζ 3029 p3608_2 p3608_2 (by decide +kernel)
  have p3608_5 : (V 3608) ^ 5 = V 2354 := descent_word_chain ι hζ 2354 p3608_4 p3608_1 (by decide +kernel)
  have p3608_10 : (V 3608) ^ 10 = V 1804 := descent_word_chain ι hζ 1804 p3608_5 p3608_5 (by decide +kernel)
  have p3608_20 : (V 3608) ^ 20 = V 248 := descent_word_chain ι hζ 248 p3608_10 p3608_10 (by decide +kernel)
  have p3608_40 : (V 3608) ^ 40 = V 2749 := descent_word_chain ι hζ 2749 p3608_20 p3608_20 (by decide +kernel)
  have p3608_41 : (V 3608) ^ 41 = V 1171 := descent_word_chain ι hζ 1171 p3608_40 p3608_1 (by decide +kernel)
  have p3608_82 : (V 3608) ^ 82 = V 391 := descent_word_chain ι hζ 391 p3608_41 p3608_41 (by decide +kernel)
  have p3608_83 : (V 3608) ^ 83 = V 510 := descent_word_chain ι hζ 510 p3608_82 p3608_1 (by decide +kernel)
  have p3608_166 : (V 3608) ^ 166 = V 2721 := descent_word_chain ι hζ 2721 p3608_83 p3608_83 (by decide +kernel)
  have p3608_167 : (V 3608) ^ 167 = V 3510 := descent_word_chain ι hζ 3510 p3608_166 p3608_1 (by decide +kernel)
  have p3608_334 : (V 3608) ^ 334 = V 1950 := descent_word_chain ι hζ 1950 p3608_167 p3608_167 (by decide +kernel)
  have p3608_335 : (V 3608) ^ 335 = V 3968 := descent_word_chain ι hζ 3968 p3608_334 p3608_1 (by decide +kernel)
  have p3608_670 : (V 3608) ^ 670 = V 682 := descent_word_chain ι hζ 682 p3608_335 p3608_335 (by decide +kernel)
  have p3608_671 : (V 3608) ^ 671 = V 3291 := descent_word_chain ι hζ 3291 p3608_670 p3608_1 (by decide +kernel)
  have p3609_1 : (V 3609) ^ 1 = V 3609 := pow_one _
  have p3609_2 : (V 3609) ^ 2 = V 993 := descent_word_chain ι hζ 993 p3609_1 p3609_1 (by decide +kernel)
  have p3609_4 : (V 3609) ^ 4 = V 3028 := descent_word_chain ι hζ 3028 p3609_2 p3609_2 (by decide +kernel)
  have p3609_5 : (V 3609) ^ 5 = V 3326 := descent_word_chain ι hζ 3326 p3609_4 p3609_1 (by decide +kernel)
  have p3609_10 : (V 3609) ^ 10 = V 2089 := descent_word_chain ι hζ 2089 p3609_5 p3609_5 (by decide +kernel)
  have p3609_20 : (V 3609) ^ 20 = V 1601 := descent_word_chain ι hζ 1601 p3609_10 p3609_10 (by decide +kernel)
  have p3609_40 : (V 3609) ^ 40 = V 3934 := descent_word_chain ι hζ 3934 p3609_20 p3609_20 (by decide +kernel)
  have p3609_41 : (V 3609) ^ 41 = V 2428 := descent_word_chain ι hζ 2428 p3609_40 p3609_1 (by decide +kernel)
  have p3609_82 : (V 3609) ^ 82 = V 2215 := descent_word_chain ι hζ 2215 p3609_41 p3609_41 (by decide +kernel)
  have p3609_83 : (V 3609) ^ 83 = V 3678 := descent_word_chain ι hζ 3678 p3609_82 p3609_1 (by decide +kernel)
  have p3609_166 : (V 3609) ^ 166 = V 3083 := descent_word_chain ι hζ 3083 p3609_83 p3609_83 (by decide +kernel)
  have p3609_167 : (V 3609) ^ 167 = V 3237 := descent_word_chain ι hζ 3237 p3609_166 p3609_1 (by decide +kernel)
  have p3609_334 : (V 3609) ^ 334 = V 1683 := descent_word_chain ι hζ 1683 p3609_167 p3609_167 (by decide +kernel)
  have p3609_335 : (V 3609) ^ 335 = V 2086 := descent_word_chain ι hζ 2086 p3609_334 p3609_1 (by decide +kernel)
  have p3609_670 : (V 3609) ^ 670 = V 1556 := descent_word_chain ι hζ 1556 p3609_335 p3609_335 (by decide +kernel)
  have p3609_671 : (V 3609) ^ 671 = V 3792 := descent_word_chain ι hζ 3792 p3609_670 p3609_1 (by decide +kernel)
  have p3608_8 : (V 3608) ^ 8 = V 3268 := descent_word_chain ι hζ 3268 p3608_4 p3608_4 (by decide +kernel)
  have p3608_16 : (V 3608) ^ 16 = V 3437 := descent_word_chain ι hζ 3437 p3608_8 p3608_8 (by decide +kernel)
  have p523_1 : (V 523) ^ 1 = V 523 := pow_one _
  have p523_2 : (V 523) ^ 2 = V 101 := descent_word_chain ι hζ 101 p523_1 p523_1 (by decide +kernel)
  have p523_4 : (V 523) ^ 4 = V 3054 := descent_word_chain ι hζ 3054 p523_2 p523_2 (by decide +kernel)
  have p523_8 : (V 523) ^ 8 = V 2433 := descent_word_chain ι hζ 2433 p523_4 p523_4 (by decide +kernel)
  have p523_16 : (V 523) ^ 16 = V 523 := descent_word_chain ι hζ 523 p523_8 p523_8 (by decide +kernel)
  have hD : (V 3608+1)^671 + (V 3608)^671 = V 523 := by
    rw [hp,p3609_671,p3608_671]
    exact phi13_add_words ι ζ 3792 3291 523 (by decide +kernel)
  refine ⟨V 3608,?_,?_⟩
  · intro hx
    have hz := phi13_add_words ι ζ 3437 3608 885 (by decide +kernel)
    change V 3437 + V 3608 = V 885 at hz
    rw [← p3608_16,hx,CharTwo.add_self_eq_zero] at hz
    have hunit := phi13_mul_words ι ζ hζ 885 4077 1 (by decide +kernel)
    change V 885 * V 4077 = V 1 at hunit
    rw [← hz,zero_mul,hone] at hunit
    exact zero_ne_one hunit
  · rw [hD]
    exact p523_16

end

section

open OMA.S_oeis_a401119
variable {K : Type*} [Field K] [CharP K 2]

theorem six_le_diffUnif_eight_thirteen : 6 ≤ diffUnif 8 13 := by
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
  exact (kasami_six_fiber_certificate b t hb ht).trans
    (ncard_differenceFiber_le_diffUnif 8 13 1 (b ^ 2) one_ne_zero)

end

section

open OMA.S_oeis_a401119

theorem six_le_diffUnif_eight_fortythree : 6 ≤ diffUnif 8 43 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 43 = u ^ (2 ^ 5) * u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 43 + u ^ 43 = (u ^ (2 ^ 5) + 1) * (u ^ (2 ^ 3) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 5) * u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 43 1 (1) one_ne_zero)
  apply six_fiber_of_three_pairs 43 (1) (0) (t) (t + b ^ 3)
  · norm_num
  · have s1 : (t) ^ 2 = (t + b) := by
      linear_combination (1) * ht + (-t) * hchar
    have s2 : (t) ^ 4 = (t + b ^ 2 + b) := by
      calc
        _ = ((t) ^ 2) ^ 2 := pow_mul (t) 2 2
        _ = (t + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (b * t - t) * hchar
    have s3 : (t) ^ 8 = (t + b ^ 3 + 1) := by
      calc
        _ = ((t) ^ 4) ^ 2 := pow_mul (t) 4 2
        _ = (t + b ^ 2 + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t + b * t - t - 1) * hchar
    have s4 : (t) ^ 16 = (t + 1) := by
      calc
        _ = ((t) ^ 8) ^ 2 := pow_mul (t) 8 2
        _ = (t + b ^ 3 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s3
        _ = _ := by linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t + b ^ 3 + b) * hchar
    have s5 : (t) ^ 32 = (t + b + 1) := by
      calc
        _ = ((t) ^ 16) ^ 2 := pow_mul (t) 16 2
        _ = (t + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s4
        _ = _ := by linear_combination (1) * ht
    calc
      _ = ((t) ^ (2 ^ 5) + 1) * ((t) ^ (2 ^ 3) + 1) * ((t) ^ (2 ^ 1) + 1) * ((t) + 1) + ((t) ^ (2 ^ 5)) * ((t) ^ (2 ^ 3)) * ((t) ^ (2 ^ 1)) * (t) := hsplit (t)
      _ = ((t + b + 1) + 1) * ((t + b ^ 3 + 1) + 1) * ((t + b) + 1) * ((t) + 1) + (t + b + 1) * (t + b ^ 3 + 1) * (t + b) * (t) := by rw [show (2 : ℕ) ^ 5 = 32 by decide, show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s5, s3, s1]
      _ = _ := by linear_combination (2 * t ^ 2 + 2 * b ^ 3 * t + 4 * b * t + 6 * t + 4 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 10 * b + 8) * ht + (2 * b * t + 2 * t + 5 * b + 1) * hb + (-b ^ 3 * t + b ^ 2 * t + 3 * b * t + t - b ^ 3 + 3 * b ^ 2 + 4 * b + 1) * hchar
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
    have s4 : (t + b ^ 3) ^ 16 = (t + b ^ 3 + 1) := by
      calc
        _ = ((t + b ^ 3) ^ 8) ^ 2 := pow_mul (t + b ^ 3) 8 2
        _ = (t + b ^ 2 + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s3
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t + b * t - t - 1) * hchar
    have s5 : (t + b ^ 3) ^ 32 = (t + 1) := by
      calc
        _ = ((t + b ^ 3) ^ 16) ^ 2 := pow_mul (t + b ^ 3) 16 2
        _ = (t + b ^ 3 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s4
        _ = _ := by linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t + b ^ 3 + b) * hchar
    calc
      _ = ((t + b ^ 3) ^ (2 ^ 5) + 1) * ((t + b ^ 3) ^ (2 ^ 3) + 1) * ((t + b ^ 3) ^ (2 ^ 1) + 1) * ((t + b ^ 3) + 1) + ((t + b ^ 3) ^ (2 ^ 5)) * ((t + b ^ 3) ^ (2 ^ 3)) * ((t + b ^ 3) ^ (2 ^ 1)) * (t + b ^ 3) := hsplit (t + b ^ 3)
      _ = ((t + 1) + 1) * ((t + b ^ 2 + b) + 1) * ((t) + 1) * ((t + b ^ 3) + 1) + (t + 1) * (t + b ^ 2 + b) * (t) * (t + b ^ 3) := by rw [show (2 : ℕ) ^ 5 = 32 by decide, show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s5, s3, s1]
      _ = _ := by linear_combination (2 * t ^ 2 + 2 * b ^ 3 * t + 2 * b ^ 2 * t + 2 * b * t + 4 * t + 2 * b ^ 5 + 2 * b ^ 4 + 3 * b ^ 3 + 3 * b ^ 2 + 5 * b + 5) * ht + (2 * b * t + 2 * t + 2 * b ^ 2 + 2 * b + 1) * hb + (b ^ 2 + 2 * b) * hchar
  · apply hneq (c := b ^ 3 + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 - b ^ 2 - b - 1) * ht + (-1) * hb
  · apply hneq (c := b ^ 2)
    linear_combination (-b ^ 2) * ht + (-2 * b * t + 2 * t - b ^ 4 + b ^ 3 - b + 1) * hb + (-t - b ^ 3 - 1) * hchar
  · apply hneq (c := b + 1)
    linear_combination (-2 * t - b ^ 3 + b - 1) * hb + (b ^ 2 * t + b * t + t) * hchar

end

section

open OMA.S_oeis_a401119

theorem unique_inverse_projection_mod_255 {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 8 (d%255) = orbit 8 254 :=
by
  have h := even_subfield_admissible_residue (t:=8) (by decide) hn (by decide) hn8 hd
  obtain ⟨hb,hc,hf⟩ := Finset.mem_filter.mp h
  exact eight_orbit_of_four_witnesses (lt_of_lt_of_le (by decide : 4<6) six_le_diffUnif_eight_seven)
    (lt_of_lt_of_le (by decide : 4<6) six_le_diffUnif_eight_eleven)
    (lt_of_lt_of_le (by decide : 4<6) six_le_diffUnif_eight_thirteen)
    (lt_of_lt_of_le (by decide : 4<6) six_le_diffUnif_eight_fortythree) hb hc hf

end

section

open OMA.S_oeis_a401119

def twelvePositiveOrbits : Finset (Finset ℕ) := {orbit 12 73, orbit 12 731, orbit 12 2047}

end

section

open OMA.S_oeis_a401119

def twelveClassReps : List ℕ := [41, 59, 89, 97, 101, 157, 187, 209, 251, 283, 307, 341, 367, 397, 461, 479, 671]

end

section

open OMA.S_oeis_a401119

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

end

section

open OMA.S_oeis_a401119

def twelveReductionCode (d : ℕ) : ℕ :=
  ((twelveCodeWords.getD (d / 32) 0) / 256^(d%32)) % 256

end

section

open OMA.S_oeis_a401119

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

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem twelve_reduction_table : ∀ d : Fin 4095, twelveReducedIntegerTest d.val := by
  unfold twelveReducedIntegerTest
  decide +kernel

end

section

open OMA.S_oeis_a401119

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

end

section

open OMA.S_oeis_a401119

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

end

section

theorem exists_thirteenth_unity_in_twelve :
    ∃ ζ : GaloisField 2 12, ζ ≠ 1 ∧ ζ^13 = 1 := by
  let K := GaloisField 2 12
  obtain ⟨v,hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hcard : Nat.card K = 4096 := GaloisField.card 2 12 (by decide)
  have hv' : orderOf v = 4095 := by rw [hv,Nat.card_units,hcard]
  let u := v^(orderOf v / 13)
  have hu : orderOf u = 13 := by
    apply orderOf_pow_orderOf_div
    · rw [hv']
      decide
    · rw [hv']
      decide
  refine ⟨(u : K),?_,?_⟩
  · intro h
    have h1 : u=1 := Units.ext h
    rw [h1,orderOf_one] at hu
    omega
  · have h := pow_orderOf_eq_one u
    rw [hu] at h
    exact congrArg Units.val h

end

section

theorem phi13_root_relation {K : Type*} [Field K] [CharP K 2] {ζ : K}
    (hz : ζ ≠ 1) (hp : ζ^13 = 1) :
    ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11 := by
  let S := 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11
  have h : (ζ-1)*(S+ζ^12)=0 := by
    calc
      _ = ζ^13-1 := by dsimp [S]; ring
      _ = 0 := sub_eq_zero.mpr hp
  have h0 : S+ζ^12=0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hz)
  exact (CharTwo.add_eq_zero.mp h0).symm

end

section

theorem exists_phi13_root :
    ∃ ζ : GaloisField 2 12, ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11 := by
  obtain ⟨ζ,hz,hp⟩ := exists_thirteenth_unity_in_twelve
  exact ⟨ζ,phi13_root_relation hz hp⟩

end

section

theorem odd_relative_frobenius_iterate {K : Type*} [Field K] [CharP K 2]
    (e r : ℕ) (x : K) :
    ((iterateFrobenius K 2 e : K → K)^[r]) x = iterateFrobenius K 2 (e * r) x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Nat.mul_succ, iterateFrobenius_add_apply]

end

section

theorem odd_automorphism_four_slots_fixed {K : Type*} [Field K] [CharP K 2] [Finite K]
    (σ : K →+* K) (S : Set K) (hcard : S.ncard ≤ 4)
    (hpair : ∀ y ∈ S, y + 1 ∈ S) (hmap : ∀ y ∈ S, σ y ∈ S)
    {x : K} (hx : x ∈ S) {m : ℕ} (hm : Odd m)
    (hperiod : (σ : K → K)^[m] x = x) : σ x = x := by
  classical
  by_cases hfix : σ x = x
  · exact hfix
  have htwo : σ (σ x) = x ∨ σ (σ x) = x + 1 := by
    by_cases hshift : σ x = x + 1
    · left
      calc
        σ (σ x) = σ (x + 1) := congrArg σ hshift
        _ = (x + 1) + 1 := by rw [map_add, map_one, hshift]
        _ = x := CharTwo.add_cancel_right x 1
    have hneq (z : K) : z ≠ z + 1 := by
      intro h
      exact zero_ne_one (add_left_cancel ((add_zero z).trans h))
    have hcom : x ≠ σ x + 1 := by
      intro h
      apply hshift
      calc
        σ x = (σ x + 1) + 1 := (CharTwo.add_cancel_right (σ x) 1).symm
        _ = x + 1 := congrArg (fun y : K => y + 1) h.symm
    have hcard4 : ({x, x + 1, σ x, σ x + 1} : Set K).ncard = 4 := by
      have h0 : x ∉ ({x + 1, σ x, σ x + 1} : Set K) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hneq x, fun h => hfix h.symm, hcom⟩
      have h1 : x + 1 ∉ ({σ x, σ x + 1} : Set K) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hshift h.symm, fun h => hfix (add_right_cancel h).symm⟩
      rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
        Set.ncard_pair (hneq (σ x))]
    have hsub : ({x, x + 1, σ x, σ x + 1} : Set K) ⊆ S := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with h | h | h | h
      · rw [h]; exact hx
      · rw [h]; exact hpair x hx
      · rw [h]; exact hmap x hx
      · rw [h]; exact hpair (σ x) (hmap x hx)
    have hS : ({x, x + 1, σ x, σ x + 1} : Set K) = S :=
      Set.eq_of_subset_of_ncard_le hsub (hcard.trans hcard4.ge)
    have hret : σ (σ x) ∈ ({x, x + 1, σ x, σ x + 1} : Set K) := by
      rw [hS]
      exact hmap (σ x) (hmap x hx)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hret
    rcases hret with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hfix (σ.injective h))
    · apply False.elim
      apply hshift
      apply σ.injective
      simpa only [map_add, map_one] using h
  have hfour : Function.IsPeriodicPt (σ : K → K) 4 x := by
    change σ (σ (σ (σ x))) = x
    rcases htwo with h | h
    · exact (congrArg (fun z : K => σ (σ z)) h).trans h
    · calc
        σ (σ (σ (σ x))) = σ (σ (x + 1)) := congrArg (fun z : K => σ (σ z)) h
        _ = x := by rw [map_add, map_one, map_add, map_one, h, CharTwo.add_cancel_right]
  have hp : Function.IsPeriodicPt (σ : K → K) m x := hperiod
  have hcop : m.Coprime 4 := hm.coprime_two_right.mul_right hm.coprime_two_right
  have hg := hp.gcd hfour
  rw [show m.gcd 4 = 1 from hcop] at hg
  exact hg

end

section

theorem odd_relative_derivative_descent {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (hdu : OMA.S_oeis_a401119.diffUnif n d ≤ 4)
    (b x : GaloisField 2 n) (hb : b ^ (2 ^ e) = b)
    (hx : (x + 1) ^ d + x ^ d = b) : x ^ (2 ^ e) = x := by
  classical
  let K := GaloisField 2 n
  let σ := iterateFrobenius K 2 e
  let S := differenceFiber d (1 : K) b
  have hcard : S.ncard ≤ 4 :=
    (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero).trans hdu
  have hpair (y : K) (hy : y ∈ S) : y + 1 ∈ S := by
    change ((y + 1) + 1) ^ d + (y + 1) ^ d = b
    rw [CharTwo.add_cancel_right, add_comm]
    exact hy
  have hmap (y : K) (hy : y ∈ S) : σ y ∈ S := by
    change (σ y + 1) ^ d + (σ y) ^ d = b
    have hh := congrArg σ (show (y + 1) ^ d + y ^ d = b from hy)
    simp only [map_add, map_pow, map_one] at hh
    exact hh.trans (by simpa only [σ, iterateFrobenius_def] using hb)
  have hp : (σ : K → K)^[m] x = x := by
    let : Fintype K := Fintype.ofFinite _
    have hc : Fintype.card K = 2 ^ n := by
      simpa only [K, Nat.card_eq_fintype_card] using GaloisField.card 2 n hn
    change ((iterateFrobenius K 2 e : K → K)^[m]) x = x
    rw [odd_relative_frobenius_iterate, hnm, iterateFrobenius_def, ← hc]
    exact FiniteField.pow_card x
  have hf := odd_automorphism_four_slots_fixed σ S hcard hpair hmap
    (show x ∈ S from hx) hm hp
  simpa only [σ, iterateFrobenius_def] using hf

end

section

theorem diffUnif_gt_four_of_odd_descent_witness {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (b x : GaloisField 2 n)
    (hb : b ^ (2 ^ e) = b) (hx : (x + 1) ^ d + x ^ d = b)
    (hout : x ^ (2 ^ e) ≠ x) : 4 < OMA.S_oeis_a401119.diffUnif n d := by
  by_contra h
  exact hout (odd_relative_derivative_descent hn hnm hm (Nat.le_of_not_gt h) b x hb hx)

end

section

open OMA.S_oeis_a401119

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

end

section

open OMA.S_oeis_a401119

theorem admissible_reduction_at_twelve {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)) :
    orbit 12 (d%4095) ∈ twelvePositiveOrbits := by
  have h := even_subfield_admissible_residue (t:=12) (by decide) hn (by decide) h12 hd
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp h
  exact twelve_unit_orbit_of_residual_exclusions twelve_residual_exclusions hr hc hf

end

section

open OMA.S_oeis_a401119

theorem seed_index_of_projected_orbit {t d r : ℕ} (ht : 0<t)
    (h : orbit t (d%(2^t-1)) = orbit t r) :
    ∃ i : ℕ, Nat.ModEq (2^t-1) (2^i*d) r := by
  have hr : r%(2^t-1) ∈ orbit t r := by
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_range.mpr ht, by simp⟩
  rw [← h] at hr
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hr
  refine ⟨i,?_⟩
  simpa only [Nat.ModEq, Nat.mul_mod_mod] using hi

end

section

open OMA.S_oeis_a401119

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

end

section

open OMA.S_oeis_a401119

theorem mersenne_power_modEq_iff {s i j : ℕ} (hs : 2 ≤ s) :
    Nat.ModEq (2^s-1) (2^i) (2^j) ↔ Nat.ModEq s i j := by
  have hred (k : ℕ) : (2^k)%(2^s-1) = 2^(k%s) := by
    have he := power_index_remainder s 1 k
    simp only [mul_one] at he
    exact he.trans (Nat.mod_eq_of_lt (power_lt_modulus hs (Nat.mod_lt _ (by omega))))
  constructor
  · intro h
    change (2^i)%(2^s-1)=(2^j)%(2^s-1) at h
    rw [hred,hred] at h
    exact Nat.pow_right_injective (by decide : 2≤(2:ℕ)) h
  · intro h
    change (2^i)%(2^s-1)=(2^j)%(2^s-1)
    rw [hred,hred]
    exact congrArg (fun k:ℕ=>2^k) (show i%s=j%s from h)

end

section

open OMA.S_oeis_a401119

theorem simultaneous_seed_index {t u d r i j : ℕ} (ht : 2≤t) (hu : 2≤u)
    (hc : Nat.gcd (2^(Nat.gcd t u)-1) d=1)
    (hi : Nat.ModEq (2^t-1) (2^i*d) r) (hj : Nat.ModEq (2^u-1) (2^j*d) r) :
    ∃ k < Nat.lcm t u, Nat.ModEq (Nat.lcm (2^t-1) (2^u-1)) (2^k*d) r := by
  let g := Nat.gcd t u
  have hg : 0<g := Nat.gcd_pos_of_pos_left u (by omega)
  have hphase : Nat.ModEq g i j := by
    by_cases h1 : g=1
    · change i % g = j % g
      rw [h1]
      exact (Nat.mod_one i).trans (Nat.mod_one j).symm
    · have hti : Nat.ModEq (2^g-1) (2^i*d) r :=
        Nat.ModEq.of_dvd (subfield_mersenne_dvd (Nat.gcd_dvd_left t u)) hi
      have huj : Nat.ModEq (2^g-1) (2^j*d) r :=
        Nat.ModEq.of_dvd (subfield_mersenne_dvd (Nat.gcd_dvd_right t u)) hj
      exact (mersenne_power_modEq_iff (by omega : 2≤g)).mp
        (Nat.ModEq.cancel_right_of_coprime hc (hti.trans huj.symm))
  let k := Nat.chineseRemainder' (n:=t) (m:=u) hphase
  refine ⟨k.val,Nat.chineseRemainder'_lt_lcm hphase (by omega) (by omega),?_⟩
  exact Nat.mod_lcm ((((mersenne_power_modEq_iff ht).mpr k.property.1).mul_right d).trans hi)
    ((((mersenne_power_modEq_iff hu).mpr k.property.2).mul_right d).trans hj)

end

section

open OMA.S_oeis_a401119

theorem simultaneous_seed_rotation {t u n d r : ℕ} (ht : 2≤t) (hu : 2≤u)
    (hn : 0<n) (htn : t∣n) (hun : u∣n) (hc : Nat.gcd d (2^n-1)=1)
    (htr : orbit t (d%(2^t-1))=orbit t r) (hur : orbit u (d%(2^u-1))=orbit u r) :
    ∃ e∈orbit n d, Nat.ModEq (Nat.lcm (2^t-1) (2^u-1)) e r := by
  obtain ⟨i,hi⟩ := seed_index_of_projected_orbit (by omega : 0<t) htr
  obtain ⟨j,hj⟩ := seed_index_of_projected_orbit (by omega : 0<u) hur
  have hg : Nat.gcd (2^(Nat.gcd t u)-1) d=1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro x hx hy
    exact Nat.gcd_eq_one_iff.mp hc x hy (hx.trans (subfield_mersenne_dvd
      ((Nat.gcd_dvd_left t u).trans htn)))
  obtain ⟨k,hk,hkr⟩ := simultaneous_seed_index ht hu hg hi hj
  let e := (2^k*d)%(2^n-1)
  have hkn : k<n := hk.trans_le (Nat.le_of_dvd hn (Nat.lcm_dvd htn hun))
  have hem : e∈orbit n d := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hkn,rfl⟩
  have hLM : Nat.lcm (2^t-1) (2^u-1) ∣ 2^n-1 :=
    Nat.lcm_dvd (subfield_mersenne_dvd htn) (subfield_mersenne_dvd hun)
  exact ⟨e,hem,(Nat.ModEq.of_dvd hLM (Nat.mod_modEq _ _)).trans hkr⟩

end

section

open OMA.S_oeis_a401119

theorem direct_three_seeds_at_twenty_four {n d : ℕ} (hn : 0<n) (h24 : 24∣n)
    (hd : d∈(Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e∈orbit n d, e%69615=69614 ∨ e%69615=49724 ∨ e%69615=39779 := by
  have h8 : 8∣n := (by decide : 8∣24).trans h24
  have h12 : 12∣n := (by decide : 12∣24).trans h24
  have ht := unique_inverse_projection_mod_255 hn h8 hd
  have hu := admissible_reduction_at_twelve hn h12 hd
  have step (r s : ℕ) (h8r : orbit 8 254=orbit 8 r) (h12s : orbit 12 s=orbit 12 r)
      (hdu : orbit 12 (d%4095)=orbit 12 s) :
      ∃ e∈orbit n d, Nat.ModEq 69615 e r := by
    have hc := (Finset.mem_filter.mp hd).2.1
    have h := simultaneous_seed_rotation (by decide : 2≤8) (by decide : 2≤12)
      hn h8 h12 hc (ht.trans h8r) (hdu.trans h12s)
    simpa only [show Nat.lcm (2^8-1) (2^12-1)=69615 by decide] using h
  simp only [twelvePositiveOrbits, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h|h|h
  · obtain ⟨e,he,hm⟩ := step 49724 73 (by decide +kernel) (by decide +kernel) h
    exact ⟨e,he,Or.inr (Or.inl hm)⟩
  · obtain ⟨e,he,hm⟩ := step 39779 731 (by decide +kernel) (by decide +kernel) h
    exact ⟨e,he,Or.inr (Or.inr hm)⟩
  · obtain ⟨e,he,hm⟩ := step 69614 2047 (by decide +kernel) (by decide +kernel) h
    exact ⟨e,he,Or.inl hm⟩

end

section

open OMA.S_oeis_a401119

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

end

section

open OMA.S_oeis_a401119

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

end

section

open OMA.S_oeis_a401119

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end

section

def archived24DirectSeed : ℕ → ℕ
  | 0 => 69614
  | 1 => 49724
  | _ => 39779

end

section

def archived24DirectCheck (e c : ℕ) : Bool :=
  if e=16777214 ∨ Nat.gcd e 16777215 ≠ 1 then true else
  match archived24Failures[c/24]? with
  | none => false
  | some w => decide (e≠0 ∧ w.1≠0 ∧
      (e=(2^(c%24)*w.1)%16777215 ∨ (e*w.1)%16777215=2^(c%24)))

end

section

def archived24DirectCodes : ℕ → Array ℕ
  | 0 => ([337,1584,530,3000,1897,3657,627,566,3289,5784,2066,6480,3680,6766,32,6269,
      4865,4924,938,6132,5929,3772,2139,5784,6649,7638,4634,7209,5289,369,1540,7173,
      4901,4890,3817,6476,6329,6283,3483,6094,7873,1648,6074,2473,1640,2755,1277,8221,
      2370,5561,6746,4855,892,3611,4683,5451,6778,2266,800,562,2470,4764,2980,777,
      6232,2335,6979,4915,1291,6291,4878,5824,684,6914,2450,3517,6671,7780,1086,8531,
      3713,6520,3763,5406,8561,6480,961,5780,4809,1929,3813,2157,5951,3894,1556,6224,
      4654,2395,3749,7155,7650,3000,2537,3726,4304,5444,5428,8219,915,3634,2741,6852,
      883,5295,2289,5363,4715,3515,2171,659,983,2495,3839,645,1098,2586,2243,661,
      4840,6257,550,6247,6201,7215,2358,4940,6903,2427,375,4832,754,2086,1039,3564,
      2345,4717,5418,1049,6681,846,2445,6309,6207,4503,1919,6874,869,2527,5764,2996,
      3688,3738,0,5034,5816,3788,2196,5387,4786,6897,8533,5365,2312,40,4037,6687,
      858,5474,359,823,958,1935,5494,6934,4815,6178,4701,4051,6878,6965,6460,6782,
      2320,2404,6512,2420,6182,8444,3795,2173,3663,7796,5551,7895,731,8428,2574,3311,
      833,4497,933,5469,4790,2381,3501,4312,2295,6319,6157,6155,3638,5022,5389,3703,
      808,908,1584,6852,2270,6132,3613,3906,783,4764,2245,3564,758,2196,733,684,
      0] : List ℕ).toArray
  | 1 => ([146,1440,1201,1374,411,4152,2665,1269,1754,3121,3961,1567,604,998,5089,2603,
      3146,7236,3455,384,281,6732,2923,6036,1838,1708,2893,4001,471,3396,1501,2004,
      254,100,7297,8499,3339,1531,7705,7627,3879,4255,7820,3037,2116,2511,8041,1687,
      1796,6019,7434,4131,4539,7024,7097,8327,5167,8397,7277,0,702,4222,5758,4401,
      5597,8014,8278,4348,1023,4457,8416,5579,7514,1482,8076,3582,3460,8175,5072,2817,
      3079,8606,5652,4983,5979,1729,4602,599,8018,7738,2061,5197,1353,1136,58,4110,
      8138,6987,4029,2974,4512,2034,1666,5667,8282,3260,2624,6101,4660,7911,6938,3312,
      8450,5535,1944,7682,2838,3100,6617,7667,335,1895,3287,4487,201,4246,5860,451,
      5133,7151,2733,7371,5510,3233,8104,1332,7604,8333,7352,1304,2560,3188,121,4092,
      7835,6815,6365,4958,6587,13,525,4427,3203,188,227,8188,3533,6572,7337,5276,
      8495,4327,7477,1072,5618,308,6441,7577,1178,2768,7271,6821,5839,5008,6386,8238,
      8119,5304,1115,5952,2111,2950,1157,5913,1809,7495,7925,2796,2214,6063,8590,6532,
      5215,7862,5051,2705,7124,1865,7768,4064,5881,7550,3938,3854,3058,5343,6696,8363,
      7953,4194,7402,4629,5698,1987,1426,79,1395,7070,5731,6420,4733,4575,1621,3917,
      8628,5233,6644,3379,5148,498,7052,7193,7974,2859,2645,1241,4285,3423,6344,7453,
      4369] : List ℕ).toArray
  | _ => ([384,577,1944,172,3312,2089,4512,1171,5304,3433,5952,1251,6696,429,2004,2954,
      4429,229,3265,437,4977,4676,8038,4226,1873,6793,5702,2715,5177,7129,2877,4265,
      4590,7249,1815,1780,6835,4202,7588,3089,7760,5111,7475,4011,6732,4364,313,5195,
      4283,3035,1619,11,7236,8305,8602,5080,4122,8473,7327,5115,1198,3958,5638,6958,
      4747,2776,1064,3172,7087,7291,8470,1386,1223,7505,6115,3116,5919,207,7016,6447,
      5529,1017,7804,1973,8158,1834,8628,2930,5849,7837,1413,5685,7389,3166,3357,465,
      2552,2891,6005,292,7939,8204,8258,1697,7567,1724,3223,6589,2132,5506,3850,994,
      4569,7613,7534,1470,7319,8365,3396,2632,143,1751,3143,4391,5255,5903,507,166,
      0,6607,4182,5260,8096,7669,7905,116,7066,620,7742,3205,5997,2505,8063,2823,
      7360,3244,3547,3365,8076,4611,6628,1144,5225,5581,4557,3062,5000,5053,4447,1359,
      6420,2043,5652,1670,5148,2605,4092,89,2796,1117,1332,62,2909,6379,3476,7422,
      4152,7858,7994,1231,8129,1440,1577,6406,2850,7702,2687,714,5611,5717,7108,8570,
      1312,1774,2695,6556,6548,7183,7546,4072,6036,3873,1517,4407,2022,7406,8347,3594,
      4465,3991,7451,4149,7005,271,1855,8302,4337,7727,3931,8379,2226,8408,8250,6057,
      250,8169,5876,7036,5738,486,4954,1430,6352,2659,1499,3983,8517,7986,3417,5337,
      7959] : List ℕ).toArray

end

section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem archived24_direct_lookup_table :
    (List.range 3).all (fun i => (List.range 241).all (fun j =>
      archived24DirectCheck (archived24DirectSeed i + 69615*j)
        (((archived24DirectCodes i)[j]?).getD 0))) = true := by
  decide +kernel

end

section

theorem archived24_direct_inverse_or_row {e : ℕ}
    (he : e<16777215) (hc : Nat.gcd e 16777215=1)
    (hs : e%69615=69614 ∨ e%69615=49724 ∨ e%69615=39779) :
    e=16777214 ∨ ∃ w∈archived24Failures, ∃ k<24, e≠0 ∧ w.1≠0 ∧
      (e=(2^k*w.1)%16777215 ∨ (e*w.1)%16777215=2^k) := by
  by_cases hinv : e=16777214
  · exact Or.inl hinv
  right
  have code (i : ℕ) (hi : i<3) (hr : e%69615=archived24DirectSeed i) :
      ∃ c : ℕ, archived24DirectCheck e c = true := by
    have h1 := List.all_eq_true.mp archived24_direct_lookup_table i (List.mem_range.mpr hi)
    have h2 := List.all_eq_true.mp h1 (e/69615) (List.mem_range.mpr (by omega))
    change archived24DirectCheck (archived24DirectSeed i + 69615*(e/69615))
      (((archived24DirectCodes i)[e/69615]?).getD 0) = true at h2
    rw [← hr, Nat.mod_add_div] at h2
    exact ⟨_,h2⟩
  have hcode : ∃ c : ℕ, archived24DirectCheck e c = true := by
    rcases hs with h|h|h
    · exact code 0 (by decide) h
    · exact code 1 (by decide) h
    · exact code 2 (by decide) h
  obtain ⟨c,hc'⟩ := hcode
  rw [archived24DirectCheck,if_neg (not_or.mpr ⟨hinv,not_not.mpr hc⟩)] at hc'
  cases hw : archived24Failures[c/24]? with
  | none => simp [hw] at hc'
  | some w =>
    simp only [hw, decide_eq_true_eq] at hc'
    exact ⟨w,List.mem_of_getElem? hw,c%24,Nat.mod_lt _ (by decide),hc'⟩

end

section

open Polynomial

noncomputable def packed24Polynomial (R : Type*) [CommRing R] : R[X] :=
  X^24 - (X^4+X^3+X+1)

end

section

open Polynomial

theorem packed24_value_reduction {R : Type*} [CommRing R] (z : R) :
    packedValue z 24 27 = z^4+z^3+z+1 := by
  change 1 + z * (1 + z * (0 + z * (1 + z * (1 + z * packedValue z 19 0)))) = _
  rw [packed_value_zero]
  ring

end

section

open Polynomial

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem packed24_frobenius_word : packedPow 24 27 2 25 (2^24) = 2 := by decide +kernel

end

section

open Polynomial

theorem packed24_value_X {R : Type*} [CommRing R] (z : R) : packedValue z 24 2 = z := by
  change 0 + z * (1 + z * packedValue z 22 0) = z
  rw [packed_value_zero]
  ring

end

section

open Polynomial

theorem packed24_frobenius_relation {R : Type*} [CommRing R] (z : R) (h2 : (1:R)+1=0)
    (hz : z^24=z^4+z^3+z+1) : z^(2^24 : ℕ)=z := by
  have hp := packed_pow_sound z h2 (by decide : 0 < 24) 27 2 25 (2^24)
    (hz.trans (packed24_value_reduction z).symm) (by decide)
  rw [packed24_frobenius_word, packed24_value_X] at hp
  exact hp.symm

end

section

open Polynomial

theorem packed24_polynomial_divides (K : Type*) [Field K] [CharP K 2] :
    packed24Polynomial K ∣ (X^(2^24 : ℕ)-X : K[X]) := by
  let f := packed24Polynomial K
  let z := AdjoinRoot.root f
  have h2 : (1 : AdjoinRoot f) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (AdjoinRoot.of f) (CharTwo.add_self_eq_zero (1 : K))
  have hz : z^24 = z^4+z^3+z+1 := by
    apply sub_eq_zero.mp
    have hm := AdjoinRoot.mk_self (f:=f)
    change AdjoinRoot.mk f (X^24-(X^4+X^3+X+1))=0 at hm
    simpa only [map_sub, map_add, map_pow, map_one, AdjoinRoot.mk_X] using hm
  apply (AdjoinRoot.mk_eq_zero (f := f)).mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr (packed24_frobenius_relation z h2 hz)

end

section

open Polynomial

theorem packed24_exists_root :
    ∃ z : GaloisField 2 24, z^24=z^4+z^3+z+1 := by
  let K := GaloisField 2 24
  have hs : (X^(2^24 : ℕ)-X : K[X]).Splits := by
    rw [← GaloisField.card 2 24 (by decide : (24:ℕ)≠0)]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hn : (X^(2^24 : ℕ)-X : K[X])≠0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    norm_num at hh
  have hf : (packed24Polynomial K).Splits := hs.of_dvd hn (packed24_polynomial_divides K)
  have hdeg : (packed24Polynomial K).natDegree=24 := by
    unfold packed24Polynomial
    compute_degree <;> norm_num
  obtain ⟨z,hz⟩ := hf.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne (by
    rw [hdeg]
    decide))
  refine ⟨z, sub_eq_zero.mp ?_⟩
  simpa only [packed24Polynomial, eval_sub, eval_add, eval_pow, eval_X, eval_one] using hz

end

section

open OMA.S_oeis_a401119

theorem packed_difference_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) {w : ℕ} (hw : 0 < w) (red k d x : ℕ)
    (hz : z^w = packedValue z w red) (hd : d < 2^k) :
    packedValue z w (packedDifference w red k d x) =
      (packedValue z w x + 1)^d + (packedValue z w x)^d := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  rw [packedDifference, packed_value_xor z h2,
    packed_pow_sound z h2 hw red (x ^^^ 1) k d hz hd,
    packed_pow_sound z h2 hw red x k d hz hd, packed_value_xor z h2,
    packed_value_one z hw]

end

section

open OMA.S_oeis_a401119

theorem packed_collision_six {n w red k d b : ℕ} (z : GaloisField 2 n)
    (hw : 0<w) (hz : z^w = packedValue z w red)
    (hi : Function.Injective (fun x : Fin (2^w) => packedValue z w x.val))
    (xs : List ℕ) (h : packedCollisionCheck w red k d b xs = true) :
    6 ≤ diffUnif n d := by
  classical
  simp only [packedCollisionCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨hd,hcard,hxs⟩ := h
  let W := (packedPairInputs xs).toFinset
  let f := packedValue z w
  have hrow {u : ℕ} (hu : u ∈ xs) :
      u < 2^w ∧ (u ^^^ 1) < 2^w ∧ (f u + 1)^d + (f u)^d = f b := by
    obtain ⟨ha,ht,hv⟩ := hxs u hu
    refine ⟨ha,ht,?_⟩
    exact (packed_difference_sound z hw red k d u hz hd).symm.trans (congrArg f hv)
  have hfull {x : ℕ} (hx : x ∈ W) : x < 2^w ∧ (f x+1)^d+(f x)^d=f b := by
    change x ∈ (packedPairInputs xs).toFinset at hx
    have hx' := List.mem_toFinset.mp hx
    obtain ⟨u,hu,hpair⟩ := List.mem_flatMap.mp hx'
    obtain ⟨hr,ht,hout⟩ := hrow hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl|rfl
    · exact ⟨hr,hout⟩
    · refine ⟨ht,?_⟩
      have hp : f (u ^^^ 1)=f u+1 := by
        rw [show f (u ^^^ 1)=f u+f 1 from packed_value_xor z (CharTwo.add_self_eq_zero _) w u 1,
          show f 1=1 from packed_value_one z hw]
      rw [hp, CharTwo.add_cancel_right, add_comm]
      exact hout
  have hinj : Set.InjOn f (W : Set ℕ) := by
    intro x hx y hy he
    let xx : Fin (2^w) := ⟨x,(hfull hx).1⟩
    let yy : Fin (2^w) := ⟨y,(hfull hy).1⟩
    exact congrArg Fin.val (hi (show packedValue z w xx.val=packedValue z w yy.val from he))
  have hsz : (W.image f).card=6 := (Finset.card_image_of_injOn hinj).trans hcard
  have hsub : (↑(W.image f) : Set (GaloisField 2 n)) ⊆ differenceFiber d 1 (f b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (hfull hx).2
  have hlow := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, hsz] at hlow
  exact hlow.trans (ncard_differenceFiber_le_diffUnif n d 1 (f b) one_ne_zero)

end

section

open Polynomial

def packed24OrderChecks : List (ℕ × ℕ) :=
  [(3,4174),(5,12030347),(7,279373),(13,11011515),(17,6156466),(241,6028929)]

end

section

open Polynomial

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed24_order_table :
    packedPow 24 27 2 24 16777215 = 1 ∧
      packed24OrderChecks.all (fun pt =>
        packedMul 24 27 ((packedPow 24 27 2 24 (16777215 / pt.1)) ^^^ 1) pt.2 == 1) =
          true := by
  decide +kernel

end

section

open Polynomial

theorem packed24_prime_check_index {p : ℕ} (hp : p.Prime) (hd : p ∣ 16777215) :
    ∃ t : ℕ, (p,t) ∈ packed24OrderChecks := by
  have hm := hp.mem_primeFactors hd (by decide : (16777215:ℕ)≠0)
  have ht : (16777215:ℕ).primeFactors={3,5,7,13,17,241} := by decide +kernel
  rw [ht] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4174,by decide⟩
  · exact ⟨12030347,by decide⟩
  · exact ⟨279373,by decide⟩
  · exact ⟨11011515,by decide⟩
  · exact ⟨6156466,by decide⟩
  · exact ⟨6028929,by decide⟩

end

section

open Polynomial

theorem packed24_root_order {K : Type*} [Field K] [CharP K 2] (z : K)
    (hz : z^24=z^4+z^3+z+1) : orderOf z=16777215 := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  have hr := hz.trans (packed24_value_reduction z).symm
  have hs (d : ℕ) (hd : d < 2^24) :
      packedValue z 24 (packedPow 24 27 2 24 d) = z^d := by
    simpa only [packed24_value_X] using
      packed_pow_sound z h2 (by decide : 0 < 24) 27 2 24 d hr hd
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [← hs 16777215 (by decide), packed24_order_table.1, packed_value_one z (by decide)]
  · intro p hp hd he
    obtain ⟨t,ht⟩ := packed24_prime_check_index hp hd
    have htab := List.all_eq_true.mp packed24_order_table.2 (p,t) ht
    have hpz : packedMul 24 27 ((packedPow 24 27 2 24 (16777215/p)) ^^^ 1) t = 1 :=
      beq_iff_eq.mp htab
    have hfold := packed_mul_sound z h2 24 27 ((packedPow 24 27 2 24 (16777215/p)) ^^^ 1) t hr
    have hlt : 16777215 / p < 2^24 :=
      (Nat.div_le_self _ _).trans_lt (by decide : 16777215 < 2^24)
    rw [hpz, packed_value_one z (by decide), packed_value_xor z h2,
      hs _ hlt, packed_value_one z (by decide), he, h2, zero_mul] at hfold
    exact one_ne_zero hfold

end

section

open Polynomial

theorem packed24_root_bijective (z : GaloisField 2 24)
    (hz : z^24=z^4+z^3+z+1) :
    Function.Bijective (fun a : Fin (2^24) => packedValue z 24 a.val) := by
  classical
  let K := GaloisField 2 24
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Nat.card K=2^24 := GaloisField.card 2 24 (by decide)
  have ho := packed24_root_order z hz
  have hn : z≠0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  let u : Kˣ := Units.mk0 z hn
  have hu : orderOf u=16777215 := (orderOf_units (y:=u)).symm.trans ho
  let g : Fin 16777215 → Kˣ := fun i=>u^i.val
  have hg : Function.Injective g := by
    intro i j hij
    have hh := pow_eq_pow_iff_modEq.mp (show u^i.val=u^j.val from hij)
    rw [hu] at hh
    exact Fin.ext (hh.eq_of_lt_of_lt i.isLt j.isLt)
  have hcard : Fintype.card (Fin 16777215)=Fintype.card Kˣ := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units, hc]
    norm_num
  have hsur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩).2
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    by_cases hx : x=0
    · exact ⟨0,(packed_value_zero z 24).trans hx.symm⟩
    · obtain ⟨i,hi⟩ := hsur (Units.mk0 x hx)
      have hpow : z^i.val=x := congrArg Units.val hi
      let word := packedPow 24 27 2 24 i.val
      refine ⟨⟨word % 2^24, Nat.mod_lt _ (by decide)⟩, ?_⟩
      change packedValue z 24 (word % 2^24)=x
      rw [packed_value_mod]
      have hh := packed_pow_sound z (CharTwo.add_self_eq_zero (1:K)) (by decide : 0<24)
        27 2 24 i.val (hz.trans (packed24_value_reduction z).symm)
        (i.isLt.trans (by decide : 16777215 < 2^24))
      exact (hh.trans (by rw [packed24_value_X, hpow]))
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]

end

section

open OMA.S_oeis_a401119

theorem packed24_collision_six {d b : ℕ} {xs : List ℕ}
    (h : packedCollisionCheck 24 27 24 d b xs = true) : 6 ≤ diffUnif 24 d := by
  obtain ⟨z,hz⟩ := packed24_exists_root
  exact packed_collision_six z (by decide) (hz.trans (packed24_value_reduction z).symm)
    (packed24_root_bijective z hz).1 xs h

end

section

open OMA.S_oeis_a401119

theorem twenty_four_symmetry_preserves_du {d r j : ℕ} (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < 24)
    (h : d = (2^j*r)%16777215 ∨ (d*r)%16777215 = 2^j) : diffUnif 24 d = diffUnif 24 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 24 r j (by decide) hr hd
  · have hs : j + (24-j) = 24 := by omega
    have hp : (d*(2^(24-j)*r))%16777215 = 1 := by
      calc
        (d*(2^(24-j)*r))%16777215 = ((d*r)*2^(24-j))%16777215 := by ac_rfl
        _ = (((d*r)%16777215)*2^(24-j))%16777215 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ←pow_add, hs]; decide
    exact (diffUnif_eq_of_mod_inverse 24 d (2^(24-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hp).trans
        (diffUnif_frobenius 24 r (24-j))

end

section

open OMA.S_oeis_a401119

theorem archived24_direct_admissible_orbit
    (hrows : archived24Failures.all archived24RowCheck = true) {d : ℕ}
    (hd : d∈(Finset.Icc 1 (2^24-2)).filter
      (fun j => Nat.gcd j (2^24-1)=1 ∧ diffUnif 24 j=4)) :
    orbit 24 d=orbit 24 16777214 := by
  obtain ⟨e,he,hs⟩ := direct_three_seeds_at_twenty_four (by decide) (by decide) hd
  have hc := (Finset.mem_filter.mp hd).2.1
  obtain ⟨he1,he2⟩ := Finset.mem_Icc.mp (orbit_member_Icc (by decide : 2≤24) hc he)
  change e≤16777214 at he2
  have hec := orbit_member_coprime (by decide : 0<24) hc he
  have hedge := archived24_direct_inverse_or_row (by omega : e<16777215) hec hs
  have hev : e=16777214 := by
    rcases hedge with h|⟨w,hw,k,hk,he0,hw0,hh⟩
    · exact h
    · obtain ⟨r,cl,b,x,y,z⟩ := w
      have hrow := List.all_eq_true.mp hrows (r,cl,b,x,y,z) hw
      have hhigh := packed24_collision_six (d:=r) (b:=b) (xs:=[x,y,z]) hrow
      have hsame := twenty_four_symmetry_preserves_du he0 hw0 hk hh
      change diffUnif 24 e=diffUnif 24 r at hsame
      have hde : diffUnif 24 d=4 := (Finset.mem_filter.mp hd).2.2
      have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hshift : diffUnif 24 e=diffUnif 24 d := by
        obtain ⟨k',_,hp⟩ := Finset.mem_image.mp he
        rw [← hp]
        exact diffUnif_shift_mod 24 d k' (by decide) (by omega) (by omega)
      omega
  exact (orbit_eq_of_mem (by decide : 0<24) he).symm.trans (congrArg (orbit 24) hev)

end

section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem archived24_full_kernel_replay : archived24Failures.all archived24RowCheck = true := by
  have partition : archived24Failures = ((archived24Failures.drop 0).take 32) ++
      ((archived24Failures.drop 32).take 31) ++
      ((archived24Failures.drop 63).take 31) ++
      ((archived24Failures.drop 94).take 30) ++
      ((archived24Failures.drop 124).take 31) ++
      ((archived24Failures.drop 155).take 30) ++
      ((archived24Failures.drop 185).take 29) ++
      ((archived24Failures.drop 214).take 30) ++
      ((archived24Failures.drop 244).take 30) ++
      ((archived24Failures.drop 274).take 29) ++
      ((archived24Failures.drop 303).take 29) ++
      ((archived24Failures.drop 332).take 28) := by decide +kernel
  have collect (s01 s02 s03 s04 s05 s06 s07 s08 s09 s10 s11 s12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
      (hs01 : s01.all archived24RowCheck = true)
      (hs02 : s02.all archived24RowCheck = true)
      (hs03 : s03.all archived24RowCheck = true)
      (hs04 : s04.all archived24RowCheck = true)
      (hs05 : s05.all archived24RowCheck = true)
      (hs06 : s06.all archived24RowCheck = true)
      (hs07 : s07.all archived24RowCheck = true)
      (hs08 : s08.all archived24RowCheck = true)
      (hs09 : s09.all archived24RowCheck = true)
      (hs10 : s10.all archived24RowCheck = true)
      (hs11 : s11.all archived24RowCheck = true)
      (hs12 : s12.all archived24RowCheck = true)
      : (s01 ++ s02 ++ s03 ++ s04 ++ s05 ++ s06 ++ s07 ++ s08 ++ s09 ++ s10 ++ s11 ++ s12).all archived24RowCheck = true := by
    simp only [List.all_append]
    rw [hs01, hs02, hs03, hs04, hs05, hs06, hs07, hs08, hs09, hs10, hs11, hs12]
    decide +kernel
  exact (congrArg (fun xs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) => xs.all archived24RowCheck) partition).trans (collect
    ((archived24Failures.drop 0).take 32) ((archived24Failures.drop 32).take 31) ((archived24Failures.drop 63).take 31)
    ((archived24Failures.drop 94).take 30) ((archived24Failures.drop 124).take 31) ((archived24Failures.drop 155).take 30)
    ((archived24Failures.drop 185).take 29) ((archived24Failures.drop 214).take 30) ((archived24Failures.drop 244).take 30)
    ((archived24Failures.drop 274).take 29) ((archived24Failures.drop 303).take 29) ((archived24Failures.drop 332).take 28)
    (joint24_three_segment_packet_1.1) (joint24_three_segment_packet_1.2.1)
    (joint24_three_segment_packet_1.2.2) (joint24_three_segment_packet_2.1)
    (joint24_three_segment_packet_2.2.1) (joint24_three_segment_packet_2.2.2)
    (joint24_three_segment_packet_3.1) (joint24_three_segment_packet_3.2.1)
    (joint24_three_segment_packet_3.2.2) (joint24_three_segment_packet_4.1)
    (joint24_three_segment_packet_4.2.1) (joint24_three_segment_packet_4.2.2))

end

section

open OMA.S_oeis_a401119

theorem joint120_of_projected_orbits {n d r : ℕ} (hn : 0<n) (h20 : 20∣n) (h24 : 24∣n)
    (hc : Nat.gcd d (2^n-1)=1) (hr : r∈joint120Seeds)
    (ha : orbit 20 (d%1048575)=orbit 20 r) (hb : orbit 24 (d%16777215)=orbit 24 r) :
    d%1172811214575∈joint120Residues ∧
    ∃ e∈orbit n d, Nat.ModEq 1172811214575 e r := by
  have hgr : Nat.gcd 15 r=1 := by
    simp only [joint120Seeds,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> decide
  have phase (t : ℕ) (ht : 0<t) (h : orbit t (d%(2^t-1))=orbit t r) :
      ∃ i : ℕ, Nat.ModEq (2^t-1) (2^i*r) d := by
    have hx : d%(2^t-1)∈orbit t r := by
      rw [←h]
      apply Finset.mem_image.mpr
      exact ⟨0,Finset.mem_range.mpr ht,by simp⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := phase 20 (by decide) ha
  obtain ⟨j,hj⟩ := phase 24 (by decide) hb
  obtain ⟨k,hk,hm⟩ := simultaneous_seed_index (t:=20) (u:=24) (d:=r) (r:=d)
    (by decide) (by decide) (by change Nat.gcd 15 r=1; exact hgr) hi hj
  constructor
  · apply Finset.mem_biUnion.mpr
    refine ⟨r,hr,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ?_,?_⟩⟩
    · exact hk
    · exact hm
  · exact simultaneous_seed_rotation (t:=20) (u:=24) (by decide) (by decide) hn h20 h24 hc ha hb

end

section

open OMA.S_oeis_a401119

theorem admissible_mod_lcm_twenty_twentyfour {n d : ℕ} (hn : 0<n) (h120 : 120∣n)
    (hd : d∈(Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%1172811214575∈joint120Residues ∧
      ∃ e∈orbit n d, ∃ r∈joint120Seeds, Nat.ModEq 1172811214575 e r := by
  have h20 : 20∣n := (by decide : 20∣120).trans h120
  have h24 : 24∣n := (by decide : 24∣120).trans h120
  have h2 := even_subfield_admissible_residue (t:=20) (by decide) hn (by decide) h20 hd
  have h4 := even_subfield_admissible_residue (t:=24) (by decide) hn (by decide) h24 hd
  have p := twenty_direct_residue_restrictions h2
  have h := twenty_pointwise_from_verified_classes h2 p.1 p.2 twenty_all_direct_reference_exclusions
  have z := archived24_direct_admissible_orbit archived24_full_kernel_replay h4
  have hc := (Finset.mem_filter.mp hd).2.1
  have go (s r : ℕ) (hs : orbit 20 (d%1048575)=orbit 20 s) (hr : r∈joint120Seeds)
      (p : orbit 20 s=orbit 20 r) (q : orbit 24 16777214=orbit 24 r) :
      d%1172811214575∈joint120Residues ∧
        ∃ e∈orbit n d, ∃ v∈joint120Seeds, Nat.ModEq 1172811214575 e v := by
    obtain ⟨hy,e,he,hm⟩ := joint120_of_projected_orbits hn h20 h24 hc hr (hs.trans p) (z.trans q)
    exact ⟨hy,e,he,r,hr,hm⟩
  simp only [twentySurvivingOrbits,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h
  · exact go 983039 1172811214574 h (by decide) (by decide +kernel) (by decide +kernel)
  · exact go 1057 2365587314 h (by decide) (by decide +kernel) (by decide +kernel)
  · exact go 370027 827737456454 h (by decide) (by decide +kernel) (by decide +kernel)

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem joint120_residue_count : joint120Residues.card=360 := by decide +kernel

end

section

open OMA.S_oeis_a401119

theorem joint120_residue_proportion :
    Nat.totient 1172811214575=1105920000*joint120Residues.card := by
  rw [joint120_residue_count]
  calc
    Nat.totient 1172811214575 = Nat.totient 9*Nat.totient 25*Nat.totient 7*Nat.totient 11*Nat.totient 13*Nat.totient 17*Nat.totient 31*Nat.totient 41*Nat.totient 241 := by
      rw [show 1172811214575=4866436575*241 by decide,Nat.totient_mul (by decide : Nat.Coprime 4866436575 241),
        show 4866436575=118693575*41 by decide,Nat.totient_mul (by decide : Nat.Coprime 118693575 41),
        show 118693575=3828825*31 by decide,Nat.totient_mul (by decide : Nat.Coprime 3828825 31),
        show 3828825=225225*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 225225 17),
        show 225225=17325*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 17325 13),
        show 17325=1575*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 1575 11),
        show 1575=225*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 225 7),
        show 225=9*25 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 25)]
    _ = _ := by decide +kernel

end

end MathFleet.W23.A401119
