import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Power
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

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

end MathFleet.W23.A401119
