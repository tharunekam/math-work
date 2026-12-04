import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Power
import Mathlib

namespace MathFleet.W23.A401119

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

end MathFleet.W23.A401119
