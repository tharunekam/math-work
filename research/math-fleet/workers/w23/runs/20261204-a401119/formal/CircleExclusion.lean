import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.BinaryPairBound
import FleetResearch.W23.A401119.MinusNihoTrace
import FleetResearch.W23.A401119.BaseInverseAS
import FleetResearch.W23.A401119.TraceOneImage
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

theorem same_binary_pair_symmetric {a b : K} (h : a=b ∨ a=b+1) : b=a ∨ b=a+1 := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,CharTwo.add_cancel_right])

theorem fixed_separate_from_trace_one (m : ℕ) (t x : K)
    (ht : t^(2^m)=t) (hx : x^(2^m)=x+1) : ¬ (t=x ∨ t=x+1) := by
  have hneq : x≠x+1 := by
    intro h
    exact zero_ne_one (add_left_cancel (show x+0=x+1 by simpa using h))
  rintro (h | h)
  · rw [h,hx] at ht
    exact hneq ht.symm
  · rw [h,trace_one_conjugate m x hx] at ht
    exact hneq ht

theorem three_disjoint_pairs_exclude {n d : ℕ} (a b c y : GaloisField 2 n)
    (hab : ¬ (a=b ∨ a=b+1)) (hac : ¬ (a=c ∨ a=c+1)) (hbc : ¬ (b=c ∨ b=c+1))
    (ha : (a+1)^d+a^d=y) (hb : (b+1)^d+b^d=y) (hc : (c+1)^d+c^d=y) :
    4 < OMA.S_oeis_a401119.diffUnif n d := by
  let X : Fin 3 → GaloisField 2 n := ![a,b,c]
  have hs : ∀ i j, X i=X j ∨ X i=X j+1 → i=j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hab h).elim
      | exact (hac h).elim
      | exact (hbc h).elim
      | exact (hab (same_binary_pair_symmetric h)).elim
      | exact (hac (same_binary_pair_symmetric h)).elim
      | exact (hbc (same_binary_pair_symmetric h)).elim
  have ho : ∀ i, (X i+1)^d+(X i)^d = y := by
    intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc
  have h := twice_index_card_le_diffUnif X y hs ho
  change 2*3 ≤ _ at h
  omega

theorem trace_one_frobenius_slope_output {m t j : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hs : Nat.ModEq (2^m+1) (2*t+1) (2^j)) (x w : K) (hw : w^(2^m+1)=1)
    (hx : x^(2^m)=x+1) (hwx : w^2=(x+1)/x) :
    (x+1)^minusNihoExponent m t + x^minusNihoExponent m t = (normOneCoord w)^(2^j+1) := by
  rw [trace_one_minus_niho_derivative hm ht x w hx hwx]
  have hp := pow_eq_pow_of_modEq hs hw
  rw [hp]
  unfold normOneCoord
  rw [pow_succ,add_pow_char_pow,inv_pow,mul_comm]

theorem two_trace_circle_and_base_exclude {m t j : ℕ} (hm : 2 ≤ m) (ht : 0 < t)
    (hs : Nat.ModEq (2^m+1) (2*t+1) (2^j)) (u v : GaloisField 2 (m+m))
    (hu : u≠0) (hv : v≠0) (hne : u≠v)
    (huf : u^(2^m)=u) (hvf : v^(2^m)=v)
    (hut : asTraceSum m u⁻¹=1) (hvt : asTraceSum m v⁻¹=1)
    (he : u^(2^j+1)=v^(2^j+1)) (hzero : asTraceSum m (u^(2^j+1))⁻¹=0) :
    4 < OMA.S_oeis_a401119.diffUnif (m+m) (minusNihoExponent m t) := by
  have hm0 : 0 < m := by omega
  obtain ⟨x,w,hwu,hw,hw1,hxw,hxf,hxq⟩ := exists_trace_one_pair_of_asTrace hm0 hu huf hut
  obtain ⟨y,z,hzv,hz,hz1,hyz,hyf,hyq⟩ := exists_trace_one_pair_of_asTrace hm0 hv hvf hvt
  have hfix : (u^(2^j+1))^(2^m)=u^(2^j+1) := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,huf]
  obtain ⟨b,hbf,hbf1,_,_,hbi,_⟩ := asInverse_fixed_pair_of_trace_zero hm0
    (pow_ne_zero _ hu) hfix hzero
  have hb : (b+1)^minusNihoExponent m t+b^minusNihoExponent m t = u^(2^j+1) := by
    rw [minus_niho_on_subfield hm ht _ hbf1,minus_niho_on_subfield hm ht _ hbf,add_comm]
    exact hbi
  have hsep : ¬ (x=y ∨ x=y+1) := by
    intro hp
    rw [hxw,hyz] at hp
    have hz0 : z≠0 := by
      rintro rfl
      rw [zero_pow (by omega : 2^m+1≠0)] at hz
      exact zero_ne_one hz
    rcases (normOneLift_pair_iff hz0 hz1).mp hp with h | h
    · apply hne
      rw [← hwu,← hzv,h]
    · apply hne
      rw [← hwu,← hzv,h,normOneCoord_inv]
  apply three_disjoint_pairs_exclude b x y (u^(2^j+1))
    (fixed_separate_from_trace_one m b x hbf hxf)
    (fixed_separate_from_trace_one m b y hbf hyf) hsep hb
  · rw [trace_one_frobenius_slope_output hm0 ht hs x w hw hxf hxq,hwu]
  · rw [trace_one_frobenius_slope_output hm0 ht hs y z hz hyf hyq,hzv,he]

end MathFleet.W23.A401119
