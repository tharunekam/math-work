import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Word
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

theorem descent_word_chain {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)
    {y : K} {m n a b : ℕ} (c : ℕ)
    (hm : y^m=phi13WordVal ι ζ a) (hn : y^n=phi13WordVal ι ζ b)
    (hc : ∀ i : Fin 12, phi13Decode c i = phi13Mul (phi13Decode a) (phi13Decode b) i) :
    y^(m+n)=phi13WordVal ι ζ c := by
  rw [pow_add,hm,hn]
  exact phi13_mul_words ι ζ hζ a b c hc

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_41 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^41+x^41)^16 = (x+1)^41+x^41 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_5 : (V 686) ^ 5 = V 68 := descent_word_chain ι hζ 68 p686_4 p686_1 (by decide +kernel)
  have p686_10 : (V 686) ^ 10 = V 4079 := descent_word_chain ι hζ 4079 p686_5 p686_5 (by decide +kernel)
  have p686_20 : (V 686) ^ 20 = V 2304 := descent_word_chain ι hζ 2304 p686_10 p686_10 (by decide +kernel)
  have p686_40 : (V 686) ^ 40 = V 520 := descent_word_chain ι hζ 520 p686_20 p686_20 (by decide +kernel)
  have p686_41 : (V 686) ^ 41 = V 2394 := descent_word_chain ι hζ 2394 p686_40 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_4 : (V 687) ^ 4 = V 2666 := descent_word_chain ι hζ 2666 p687_2 p687_2 (by decide +kernel)
  have p687_5 : (V 687) ^ 5 = V 2176 := descent_word_chain ι hζ 2176 p687_4 p687_1 (by decide +kernel)
  have p687_10 : (V 687) ^ 10 = V 514 := descent_word_chain ι hζ 514 p687_5 p687_5 (by decide +kernel)
  have p687_20 : (V 687) ^ 20 = V 36 := descent_word_chain ι hζ 36 p687_10 p687_10 (by decide +kernel)
  have p687_40 : (V 687) ^ 40 = V 1040 := descent_word_chain ι hζ 1040 p687_20 p687_20 (by decide +kernel)
  have p687_41 : (V 687) ^ 41 = V 2395 := descent_word_chain ι hζ 2395 p687_40 p687_1 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have hD : (V 686+1)^41 + (V 686)^41 = V 1 := by
    rw [hp,p687_41,p686_41]
    exact phi13_add_words ι ζ 2395 2394 1 (by decide +kernel)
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
    rw [hone,one_pow]

set_option maxHeartbeats 2200000 in
theorem odd_twelfth_certificate_101 {ζ : K} (ι : ZMod 2 →+* K)
    (hζ : ζ^12 = 1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ x : K, x^16 ≠ x ∧ ((x+1)^101+x^101)^16 = (x+1)^101+x^101 := by
  let V := phi13WordVal ι ζ
  have hone : V 1 = 1 := phi13Word_one ι ζ
  have hp : V 686+1 = V 687 := by
    rw [← hone]
    exact phi13_add_words ι ζ 686 1 687 (by decide +kernel)
  have p686_1 : (V 686) ^ 1 = V 686 := pow_one _
  have p686_2 : (V 686) ^ 2 = V 1142 := descent_word_chain ι hζ 1142 p686_1 p686_1 (by decide +kernel)
  have p686_3 : (V 686) ^ 3 = V 791 := descent_word_chain ι hζ 791 p686_2 p686_1 (by decide +kernel)
  have p686_6 : (V 686) ^ 6 = V 317 := descent_word_chain ι hζ 317 p686_3 p686_3 (by decide +kernel)
  have p686_12 : (V 686) ^ 12 = V 1369 := descent_word_chain ι hζ 1369 p686_6 p686_6 (by decide +kernel)
  have p686_24 : (V 686) ^ 24 = V 3638 := descent_word_chain ι hζ 3638 p686_12 p686_12 (by decide +kernel)
  have p686_25 : (V 686) ^ 25 = V 1043 := descent_word_chain ι hζ 1043 p686_24 p686_1 (by decide +kernel)
  have p686_50 : (V 686) ^ 50 = V 389 := descent_word_chain ι hζ 389 p686_25 p686_25 (by decide +kernel)
  have p686_100 : (V 686) ^ 100 = V 27 := descent_word_chain ι hζ 27 p686_50 p686_50 (by decide +kernel)
  have p686_101 : (V 686) ^ 101 = V 1948 := descent_word_chain ι hζ 1948 p686_100 p686_1 (by decide +kernel)
  have p687_1 : (V 687) ^ 1 = V 687 := pow_one _
  have p687_2 : (V 687) ^ 2 = V 1143 := descent_word_chain ι hζ 1143 p687_1 p687_1 (by decide +kernel)
  have p687_3 : (V 687) ^ 3 = V 1486 := descent_word_chain ι hζ 1486 p687_2 p687_1 (by decide +kernel)
  have p687_6 : (V 687) ^ 6 = V 3873 := descent_word_chain ι hζ 3873 p687_3 p687_3 (by decide +kernel)
  have p687_12 : (V 687) ^ 12 = V 1705 := descent_word_chain ι hζ 1705 p687_6 p687_6 (by decide +kernel)
  have p687_24 : (V 687) ^ 24 = V 1251 := descent_word_chain ι hζ 1251 p687_12 p687_12 (by decide +kernel)
  have p687_25 : (V 687) ^ 25 = V 3574 := descent_word_chain ι hζ 3574 p687_24 p687_1 (by decide +kernel)
  have p687_50 : (V 687) ^ 50 = V 2145 := descent_word_chain ι hζ 2145 p687_25 p687_25 (by decide +kernel)
  have p687_100 : (V 687) ^ 100 = V 2558 := descent_word_chain ι hζ 2558 p687_50 p687_50 (by decide +kernel)
  have p687_101 : (V 687) ^ 101 = V 3704 := descent_word_chain ι hζ 3704 p687_100 p687_1 (by decide +kernel)
  have p686_4 : (V 686) ^ 4 = V 2667 := descent_word_chain ι hζ 2667 p686_2 p686_2 (by decide +kernel)
  have p686_8 : (V 686) ^ 8 = V 2458 := descent_word_chain ι hζ 2458 p686_4 p686_4 (by decide +kernel)
  have p686_16 : (V 686) ^ 16 = V 846 := descent_word_chain ι hζ 846 p686_8 p686_8 (by decide +kernel)
  have p2532_1 : (V 2532) ^ 1 = V 2532 := pow_one _
  have p2532_2 : (V 2532) ^ 2 = V 2533 := descent_word_chain ι hζ 2533 p2532_1 p2532_1 (by decide +kernel)
  have p2532_4 : (V 2532) ^ 4 = V 2532 := descent_word_chain ι hζ 2532 p2532_2 p2532_2 (by decide +kernel)
  have p2532_8 : (V 2532) ^ 8 = V 2533 := descent_word_chain ι hζ 2533 p2532_4 p2532_4 (by decide +kernel)
  have p2532_16 : (V 2532) ^ 16 = V 2532 := descent_word_chain ι hζ 2532 p2532_8 p2532_8 (by decide +kernel)
  have hD : (V 686+1)^101 + (V 686)^101 = V 2532 := by
    rw [hp,p687_101,p686_101]
    exact phi13_add_words ι ζ 3704 1948 2532 (by decide +kernel)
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
    exact p2532_16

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

end MathFleet.W23.A401119
