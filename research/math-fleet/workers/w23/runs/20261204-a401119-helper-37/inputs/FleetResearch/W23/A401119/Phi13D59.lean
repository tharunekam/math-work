import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Word
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

/-- Composition step for a short, explicitly checked powering chain. -/
theorem phi13_pow_step (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)
    (u a b c p q : ℕ) (hp : (phi13WordVal ι ζ u)^p=phi13WordVal ι ζ a)
    (hq : (phi13WordVal ι ζ u)^q=phi13WordVal ι ζ b)
    (hm : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    (phi13WordVal ι ζ u)^(p+q)=phi13WordVal ι ζ c := by
  rw [pow_add,hp,hq]
  exact phi13_mul_words ι ζ hζ a b c hm

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_59 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^59+x^59=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 6)^1=V 6 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 6 6 6 20 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 6 20 6 120 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 6 120 120 2751 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 6 2751 6 124 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 6 124 124 2735 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 6 2735 2735 1655 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_29 := phi13_pow_step ι ζ hζ 6 1655 6 2765 28 1 p0_28 p0_1 (by decide +kernel)
  have p0_58 := phi13_pow_step ι ζ hζ 6 2765 2765 3468 29 29 p0_29 p0_29 (by decide +kernel)
  have p0_59 := phi13_pow_step ι ζ hζ 6 3468 6 3369 58 1 p0_58 p0_1 (by decide +kernel)
  have p1_1 : (V 7)^1=V 7 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 7 7 7 21 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 7 21 7 107 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 7 107 107 3002 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 7 3002 7 3544 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 7 3544 3544 3125 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 7 3125 3125 1937 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_29 := phi13_pow_step ι ζ hζ 7 1937 7 2312 28 1 p1_28 p1_1 (by decide +kernel)
  have p1_58 := phi13_pow_step ι ζ hζ 7 2312 2312 584 29 29 p1_29 p1_29 (by decide +kernel)
  have p1_59 := phi13_pow_step ι ζ hζ 7 584 7 4088 58 1 p1_58 p1_1 (by decide +kernel)
  have p2_1 : (V 264)^1=V 264 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 264 264 264 72 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 264 72 264 2626 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 264 2626 2626 3547 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 264 3547 264 2634 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 264 2634 2634 3483 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 264 3483 3483 975 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_29 := phi13_pow_step ι ζ hζ 264 975 264 3737 28 1 p2_28 p2_1 (by decide +kernel)
  have p2_58 := phi13_pow_step ι ζ hζ 264 3737 3737 995 29 29 p2_29 p2_29 (by decide +kernel)
  have p2_59 := phi13_pow_step ι ζ hζ 264 995 264 1016 58 1 p2_58 p2_1 (by decide +kernel)
  have p3_1 : (V 265)^1=V 265 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 265 265 265 73 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 265 73 265 2819 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 265 2819 2819 557 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 265 557 265 427 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 265 427 427 1103 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 265 1103 1103 3882 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_29 := phi13_pow_step ι ζ hζ 265 3882 265 1023 28 1 p3_28 p3_1 (by decide +kernel)
  have p3_58 := phi13_pow_step ι ζ hζ 265 1023 1023 2688 29 29 p3_29 p3_29 (by decide +kernel)
  have p3_59 := phi13_pow_step ι ζ hζ 265 2688 265 297 58 1 p3_58 p3_1 (by decide +kernel)
  have p4_1 : (V 1056)^1=V 1056 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 1056 1056 1056 1152 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 1056 1152 1056 3947 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 1056 3947 3947 2322 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 1056 2322 1056 2923 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 1056 2923 2923 2450 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 1056 2450 2450 782 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_29 := phi13_pow_step ι ζ hζ 1056 782 1056 1629 28 1 p4_28 p4_1 (by decide +kernel)
  have p4_58 := phi13_pow_step ι ζ hζ 1056 1629 1629 3598 29 29 p4_29 p4_29 (by decide +kernel)
  have p4_59 := phi13_pow_step ι ζ hζ 1056 3598 1056 2032 58 1 p4_58 p4_1 (by decide +kernel)
  have p5_1 : (V 1057)^1=V 1057 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 1057 1057 1057 1153 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 1057 1153 1057 4042 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 1057 4042 4042 3345 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 1057 3345 1057 2718 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 1057 2718 2718 886 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 1057 886 886 2755 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_29 := phi13_pow_step ι ζ hζ 1057 2755 1057 14 28 1 p5_28 p5_1 (by decide +kernel)
  have p5_58 := phi13_pow_step ι ζ hζ 1057 14 14 84 29 29 p5_29 p5_29 (by decide +kernel)
  have p5_59 := phi13_pow_step ι ζ hζ 1057 84 1057 1313 58 1 p5_58 p5_1 (by decide +kernel)
  have a0 : V 6+1=V 7 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 6 1 7 (by decide +kernel)
  have d0 : (V 6+1)^59+(V 6)^59=V 721 := by
    rw [a0]
    change (phi13WordVal ι ζ 7)^59+(phi13WordVal ι ζ 6)^59=phi13WordVal ι ζ 721
    rw [p1_59,p0_59]
    exact phi13_add_words ι ζ 4088 3369 721 (by decide +kernel)
  have d1 : (V 7+1)^59+(V 7)^59=V 721 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 264+1=V 265 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 264 1 265 (by decide +kernel)
  have d2 : (V 264+1)^59+(V 264)^59=V 721 := by
    rw [a2]
    change (phi13WordVal ι ζ 265)^59+(phi13WordVal ι ζ 264)^59=phi13WordVal ι ζ 721
    rw [p3_59,p2_59]
    exact phi13_add_words ι ζ 297 1016 721 (by decide +kernel)
  have d3 : (V 265+1)^59+(V 265)^59=V 721 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 1056+1=V 1057 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 1056 1 1057 (by decide +kernel)
  have d4 : (V 1056+1)^59+(V 1056)^59=V 721 := by
    rw [a4]
    change (phi13WordVal ι ζ 1057)^59+(phi13WordVal ι ζ 1056)^59=phi13WordVal ι ζ 721
    rw [p5_59,p4_59]
    exact phi13_add_words ι ζ 1313 2032 721 (by decide +kernel)
  have d5 : (V 1057+1)^59+(V 1057)^59=V 721 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 6,V 7,V 264,V 265,V 1056,V 1057]
  have hmem (i : Fin 6) : (f i+1)^59+(f i)^59=V 721 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 7 6 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 264 6 270 2673 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 264 7 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 265 6 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 265 7 270 2673 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 265 264 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 1056 6 1062 3878 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 1056 7 1063 1386 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 1056 264 1320 1513 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 1056 265 1321 2040 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 1057 6 1063 1386 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 1057 7 1062 3878 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 1057 264 1321 2040 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 1057 265 1320 1513 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 1057 1056 1 1 (by decide +kernel) (by decide +kernel)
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
  exact ⟨V 721,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

end MathFleet.W23.A401119
