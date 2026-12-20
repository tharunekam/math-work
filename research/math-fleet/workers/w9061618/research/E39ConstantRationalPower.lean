import E39ConstantDensity

namespace DenseSidon.MixedRadix.ConstantOctave
open OctaveVolume (volume geometry)
open Critical (rate rate_bounds)
open LogCritical (width width_small width_cap)

private theorem slim_count {k N : ℕ} (hk : 100000 ≤ k) (lo : capacity k ≤ N) :
    2^(labelBits k-2-2*width k) ≤ (Set.Icc 1 N ∩ sidonSet).ncard := by
  have supply := label_supply hk
  have w := width_small k
  have kcap := (Nat.le_succ k).trans (width_cap k)
  have sq := Nat.mul_le_mul kcap kcap
  rw [←Nat.pow_add] at sq
  have labelCap : labelBits k ≤ 2^(2*width k) := (label_upper k).trans (by
    simpa only [Nat.two_mul] using sq)
  let C := (Set.Icc 1 N ∩ sidonSet).ncard
  have scaled : 2^(labelBits k-2-2*width k)*2^(2*width k) ≤ C*2^(2*width k) := calc
    _ = 2^(labelBits k-2) := by rw [←Nat.pow_add]; congr 1; omega
    _ ≤ labelBits k*C := logarithmic_stage_count hk lo
    _ ≤ 2^(2*width k)*C := Nat.mul_le_mul_right _ labelCap
    _ = _ := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right scaled (Nat.two_pow_pos _)

private theorem stage_exponents {a b T k : ℕ}
    (gap : (a : ℝ) < (b : ℝ)*rate)
    (threshold : (40:ℝ)*b < (T : ℝ)*((b : ℝ)*rate-a))
    (tk : T ≤ k) (hk : 100000 ≤ k) :
    a*(volume k+2*k+4+width k) ≤ b*(labelBits k-2-2*width k) := by
  have positive : (0 : ℝ) < (b : ℝ)*rate-a := sub_pos.mpr gap
  have kr : (100000 : ℝ) ≤ k := by exact_mod_cast hk
  have tr : (T : ℝ) ≤ k := by exact_mod_cast tk
  have height := mul_le_mul_of_nonneg_right tr positive.le
  have grow : (40 : ℝ)*b ≤ (k : ℝ)*((b : ℝ)*rate-a) := threshold.le.trans height
  have v : (k : ℝ)*(k : ℝ) ≤ 2*(volume k : ℝ) := by exact_mod_cast geometry.lower k
  have area := mul_le_mul_of_nonneg_right grow (Nat.cast_nonneg k : (0 : ℝ) ≤ _)
  have mass := mul_le_mul_of_nonneg_right v positive.le
  have headroom : (20 : ℝ)*b*k ≤ ((b : ℝ)*rate-a)*(volume k : ℝ) := by
    nlinarith only [area,mass]
  have ab : (a : ℝ) ≤ b := by
    have bound := mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ _)
      (show (0 : ℝ) ≤ 1-rate by linarith [rate_bounds.2])
    nlinarith only [gap,bound]
  have w : (width k : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast width_small k
  have overhead : (a : ℝ)*(2*(k : ℝ)+4+(width k : ℝ)) ≤ (b : ℝ)*(4*(k : ℝ)) :=
    mul_le_mul ab (by linarith only [w,kr]) (by positivity) (by positivity)
  have floor : rate*(volume k : ℝ)-2 < (labelBits k : ℝ)+1 := Nat.lt_floor_add_one _
  have long := label_supply hk
  have small := width_small k
  have castSlim : ((labelBits k-2-2*width k : ℕ) : ℝ) =
      (labelBits k : ℝ)-2-2*(width k : ℝ) := by
    rw [Nat.cast_sub (by omega : 2*width k ≤ labelBits k-2),
        Nat.cast_sub (by omega : 2 ≤ labelBits k)]
    push_cast <;> rfl
  have reserve : rate*(volume k : ℝ)-3*(k : ℝ) ≤ ((labelBits k-2-2*width k : ℕ) : ℝ) := by
    rw [castSlim]
    linarith only [w,kr,floor]
  have counted := mul_le_mul_of_nonneg_left reserve (Nat.cast_nonneg b : (0 : ℝ) ≤ _)
  have bk : (0 : ℝ) ≤ (b : ℝ)*(k : ℝ) := by positivity
  have r : (a : ℝ)*((volume k : ℝ)+2*(k : ℝ)+4+(width k : ℝ)) ≤
      (b : ℝ)*((labelBits k-2-2*width k : ℕ) : ℝ) := by
    nlinarith only [headroom,overhead,counted,bk]
  exact_mod_cast r

private theorem power_from_height {a b T : ℕ} (gap : (a : ℝ) < (b : ℝ)*rate)
    (threshold : (40:ℝ)*b < (T:ℝ)*((b:ℝ)*rate-a)) :
    ∀ N ≥ capacity (max 100000 T), N^a ≤ (Set.Icc 1 N ∩ sidonSet).ncard^b := by
  intro N hN
  obtain ⟨k,hk,lo,hi⟩ := capacity_window hN
  have tall : 100000 ≤ k := (le_max_left 100000 T).trans hk
  have room := stage_exponents gap threshold ((le_max_right 100000 T).trans hk) tall
  let e := volume k+2*k+4+width k
  let available := labelBits k-2-2*width k
  have within : N ≤ 2^e := hi.le.trans (next_entropy_ceiling k).le
  calc
    N^a ≤ (2^e)^a := Nat.pow_le_pow_left within _
    _ = 2^(a*e) := by rw [←Nat.pow_mul,Nat.mul_comm e a]
    _ ≤ 2^(b*available) := Nat.pow_le_pow_right (by decide : 0 < 2) room
    _ = (2^available)^b := by rw [Nat.mul_comm b available,Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (slim_count tall lo) _

/-- Quadratic irrationality gives a uniform separation from every lower
rational with denominator b, without selecting an approximation constant. -/
theorem rational_gap {a b : ℕ} (gap : (a : ℝ) < (b : ℝ)*rate) :
    1 ≤ ((b : ℝ)*rate-a)*(3*(b : ℝ)) := by
  have eq : rate^2+2*rate=1 := by
    unfold rate
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have pos : 0 < (b : ℝ)*rate-(a : ℝ) := sub_pos.mpr gap
  have ab : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have bb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have factorPos : 0 < (b : ℝ)*rate+a+2*b := by linarith only [gap,ab,bb]
  have eqScale := congrArg (fun x : ℝ => (b : ℝ)^2*x) eq
  have factor : ((b : ℝ)*rate-a)*((b : ℝ)*rate+a+2*b) =
      (b : ℝ)^2-(a : ℝ)^2-2*a*b := by nlinarith only [eqScale]
  have strictly := mul_pos pos factorPos
  rw [factor] at strictly
  have intStrict : a^2+2*a*b < b^2 := by
    exact_mod_cast (show (a : ℝ)^2+2*a*b < (b : ℝ)^2 by linarith only [strictly])
  have whole : (a : ℝ)^2+2*a*b+1 ≤ (b : ℝ)^2 := by
    exact_mod_cast (show a^2+2*a*b+1 ≤ b^2 by omega)
  have upper : (b : ℝ)*rate+a+2*b ≤ 3*(b : ℝ) := by
    have half := mul_nonneg bb (show (0 : ℝ) ≤ 1/2-rate by linarith [rate_bounds.2])
    nlinarith only [half,gap]
  calc
    (1 : ℝ) ≤ ((b : ℝ)*rate-a)*((b : ℝ)*rate+a+2*b) := by rw [factor]; linarith only [whole]
    _ ≤ _ := mul_le_mul_of_nonneg_left upper pos.le

/-- One computable height works for every lower rational with this denominator.
The cutoff stage grows quadratically in the denominator. -/
theorem rational_power_explicit {a b : ℕ} (gap : (a : ℝ) < (b : ℝ)*rate) :
    ∀ N ≥ capacity (max 100000 (120*b^2+1)), N^a ≤ (Set.Icc 1 N ∩ sidonSet).ncard^b := by
  apply power_from_height gap
  have budget := mul_le_mul_of_nonneg_left (rational_gap gap) (show (0 : ℝ) ≤ 40*(b : ℝ) by positivity)
  have pos : 0 < (b : ℝ)*rate-(a : ℝ) := sub_pos.mpr gap
  push_cast
  nlinarith only [budget,pos]

/-- One explicit infinite Sidon set has the eventual power inequality for every
rational exponent strictly below sqrt(2)-1, with multiplicative constant one. -/
theorem rational_power {a b : ℕ} (gap : (a : ℝ) < (b : ℝ)*rate) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, N^a ≤ (Set.Icc 1 N ∩ sidonSet).ncard^b := by
  exact ⟨_,rational_power_explicit gap⟩

/-- In the integer form used by Erdős 39 R3.H2, the same set handles
every index from three through eleven. -/
theorem registered_indices_through_eleven :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∃ N₀ : ℕ, ∀ t : ℕ, 2 < t → t ≤ 11 → ∀ N ≥ N₀,
        N^(t-2) ≤ (Set.Icc 1 N ∩ A).ncard^(2*t) := by
  refine ⟨sidonSet,sidonSet_infinite,sidonSet_sidon,capacity 100000,?_⟩
  intro t low high
  have c : (41:ℝ)/100 < rate := by
    unfold rate
    have sr := Real.sqrt_nonneg (2 : ℝ)
    have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    by_contra! small
    nlinarith only [sq,mul_nonneg (show 0 ≤ 141/100-Real.sqrt 2 by linarith)
        (show 0 ≤ 141/100+Real.sqrt 2 by linarith)]
  have tl : (2 : ℝ) < t := by exact_mod_cast low
  have th : (t : ℝ) ≤ 11 := by exact_mod_cast high
  have enough := mul_lt_mul_of_pos_left c (show (0 : ℝ) < 2*(t : ℝ) by linarith)
  have castSub : ((t-2 : ℕ) : ℝ) = (t : ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ t),Nat.cast_ofNat]
  have weight : ((2*t : ℕ) : ℝ) = 2*(t : ℝ) := by push_cast <;> rfl
  have gap : ((t-2 : ℕ) : ℝ) < ((2*t : ℕ) : ℝ)*rate := by
    rw [castSub,weight]
    nlinarith only [th,enough]
  have sq : (2*t)^2 ≤ (22 : ℕ)^2 := Nat.pow_le_pow_left (by omega) _
  have small : 120*(2*t)^2+1 ≤ 100000 := by omega
  simpa only [max_eq_left small] using rational_power_explicit gap

end DenseSidon.MixedRadix.ConstantOctave
#print axioms DenseSidon.MixedRadix.ConstantOctave.rational_gap
#print axioms DenseSidon.MixedRadix.ConstantOctave.rational_power_explicit
#print axioms DenseSidon.MixedRadix.ConstantOctave.rational_power
#print axioms DenseSidon.MixedRadix.ConstantOctave.registered_indices_through_eleven
