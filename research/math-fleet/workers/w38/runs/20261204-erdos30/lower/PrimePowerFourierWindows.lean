import BoseFourierRuler
import WindowApplication
import IntervalCharacter

/-! A lower bound for the actual Sidon maximum inside prime-power square gaps. -/

namespace W38.PrimePowerFourierWindows

theorem prime_power_gap_gain (p k r : ℕ) (hp : p.Prime) (hk : k ≠ 0)
    (hq : 2 < p^k) (hshort : 6 * (r * p^k) ≤ (p^k)^2 - 1) :
    let b : ℕ := p^k
    let M : ℕ := b^2-1
    (M : ℝ) * ((b : ℝ)-r) + r*((b : ℝ)*Real.sqrt b/2-1) ≤
      (M : ℝ) * (Finset.maxSidonSubsetCard (Finset.Icc (1 : ℕ) (M-r*b)) : ℝ) := by
  let b : ℕ := p^k
  let M : ℕ := b^2-1
  change 2 < b at hq
  change 6 * (r*b) ≤ M at hshort
  have htwo : 2 ≤ b := by omega
  have hb2 : 4 ≤ b^2 := by simpa only [pow_two] using Nat.mul_le_mul htwo htwo
  have hM : 1 < M := by dsimp [M]; omega
  let : NeZero M := ⟨by omega⟩
  let : Fact (1 < M) := ⟨hM⟩
  obtain ⟨S, hs, hc, hsq⟩ := W38.BoseFourierRuler.prime_power_ruler p k M hp hk hq rfl
  change S.card = b at hc
  have hχ : (ZMod.stdAddChar (N := M)) ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : ZMod M) ≠ 0)
    apply ZMod.injective_stdAddChar
    simp only [h, AddChar.zero_apply]
  have hu (t : ZMod M) : ‖ZMod.stdAddChar t‖ = 1 := Circle.norm_coe _
  have hnorm : ‖∑ z ∈ S, ZMod.stdAddChar z‖ = Real.sqrt (S.card : ℝ) := by
    rw [hc, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hperiod : M+1 = S.card*S.card := by
    rw [hc, ← pow_two]
    exact Nat.sub_add_cancel (by omega)
  have hK : r*S.card ≤ M := by rw [hc]; omega
  have hshort' : 6*(r*S.card) ≤ M := by rwa [hc]
  have h := W38.WindowOscillation.complementary_gap_gain S hs ZMod.stdAddChar hχ hu r
    hperiod hK hnorm (W38.IntervalCharacter.short_interval_norm_lower _ hshort')
  simpa only [hc] using h

/-- A prime-power window whose complementary length is a sufficiently large
multiple of b contains at least two more marks than b-r. -/
theorem two_extra_marks (p k r : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hq : 2 < p^k)
    (hshort : 6 * (r * p^k) ≤ (p^k)^2 - 1)
    (hlarge : 3 * Real.sqrt (p^k : ℕ) ≤ (r : ℝ)) :
    p^k-r+2 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p^k)^2-1-r*p^k)) := by
  let b : ℕ := p^k
  let M : ℕ := b^2-1
  let H := Finset.maxSidonSubsetCard (Finset.Icc (1 : ℕ) (M-r*b))
  change b-r+2 ≤ H
  change 2 < b at hq
  change 6 * (r*b) ≤ M at hshort
  change 3 * Real.sqrt (b : ℝ) ≤ (r : ℝ) at hlarge
  have hpos : 0 < b^2 := pow_pos (by omega) 2
  have hM : M+1 = b*b := by rw [← pow_two]; exact Nat.sub_add_cancel hpos
  have hrb : r ≤ b := by
    by_contra! h
    have hle := Nat.mul_le_mul_right b h.le
    omega
  have hb : 0 ≤ (b : ℝ) := by positivity
  have hM' : (M : ℝ)+1 = (b : ℝ)*b := by exact_mod_cast hM
  have hrb' : (r : ℝ) ≤ b := by exact_mod_cast hrb
  have h3 : 3*(b : ℝ)^2 ≤ (r : ℝ)*((b : ℝ)*Real.sqrt b) := by
    calc
      _ = (3*Real.sqrt b)*((b : ℝ)*Real.sqrt b) := by
        have he := congrArg (fun x : ℝ => (b : ℝ)*x) (Real.sq_sqrt hb)
        nlinarith only [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlarge (by positivity)
  have hmid : (M : ℝ) < (r : ℝ)*((b : ℝ)*Real.sqrt b/2-1) := by
    nlinarith only [h3, hrb', hM', sq_nonneg ((b : ℝ)-1)]
  have hg := prime_power_gap_gain p k r hp hk hq hshort
  change (M : ℝ)*((b : ℝ)-r) + r*((b : ℝ)*Real.sqrt b/2-1) ≤ (M : ℝ)*H at hg
  by_contra! h
  have hsmall : H ≤ b-r+1 := by omega
  have hsmall' : (H : ℝ) ≤ (b : ℝ)-r+1 := by
    have ht : (H : ℝ) ≤ ((b-r+1 : ℕ) : ℝ) := by exact_mod_cast hsmall
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hrb] using ht
  nlinarith only [mul_le_mul_of_nonneg_left hsmall' (show (0 : ℝ) ≤ M by positivity), hg, hmid]

/-- A natural-number form of the gain, for any prescribed integer number of marks. -/
theorem prime_power_integer_gain (p k r s : ℕ) (hp : p.Prime) (hk : k ≠ 0)
    (hb : 4 ≤ p^k) (hshort : 6 * (r*p^k) ≤ (p^k)^2-1)
    (hr : 16*p^k*(s*s) ≤ r*r) :
    p^k+s ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p^k)^2-1-r*p^k))+r := by
  let b : ℕ := p^k
  let M : ℕ := b^2-1
  have hq : 2 < b := by change 4 ≤ b at hb; omega
  have hpos : 0 < b^2 := pow_pos (by omega) 2
  have hp2 : M+1 = b*b := by rw [← pow_two]; exact Nat.sub_add_cancel hpos
  have hfour : 4 ≤ b^2 := by
    have htwo : 2 ≤ b := by omega
    simpa only [pow_two] using Nat.mul_le_mul htwo htwo
  let : NeZero M := ⟨by dsimp [M]; omega⟩
  exact W38.WindowOscillation.integer_gain_of_mass_bound (M := M) hb hp2 hr
    (prime_power_gap_gain p k r hp hk hq hshort)

/-- An unbounded family of integer gains over b-r, with an explicit power of two as parent. -/
theorem powers_of_two_window (k : ℕ) (hk : 1 ≤ k) :
    let t : ℕ := 2^(k+2)
    let b : ℕ := t^4
    let r : ℕ := t^3
    b+2^k ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (b^2-1-r*b))+r := by
  let t : ℕ := 2^(k+2)
  have ht : t = 4*2^k := by dsimp [t]; rw [pow_add]; ring
  have htk : 2 ≤ 2^k := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
    rw [hj, pow_add, pow_one]
    have h : 0 < (2 : ℕ)^j := pow_pos (by decide) j
    omega
  have hwide : 6 < t := by omega
  have hb : 4 ≤ t^4 := by
    calc
      4 ≤ t := by omega
      _ = t*1 := (Nat.mul_one t).symm
      _ ≤ t*t^3 := Nat.mul_le_mul_left t (show 0 < t^3 from pow_pos (by omega) 3)
      _ = t^4 := by ring
  have hs : 6*(t^3*t^4) ≤ (t^4)^2-1 := by
    have h1 : 6*(t^3*t^4) < (t^4)^2 := calc
      _ < t*(t^3*t^4) := Nat.mul_lt_mul_of_pos_right hwide (by positivity)
      _ = _ := by ring
    omega
  have hmass : 16*t^4*(2^k*2^k) ≤ t^3*t^3 := by rw [ht]; apply le_of_eq; ring
  have hpow : 2^((k+2)*4) = t^4 := pow_mul _ _ _
  have he : (k+2)*4 ≠ 0 := by omega
  have h := prime_power_integer_gain 2 ((k+2)*4) (t^3) (2^k) Nat.prime_two he
    (by simpa only [hpow] using hb) (by simpa only [hpow] using hs)
    (by simpa only [hpow] using hmass)
  simpa only [hpow] using h

end W38.PrimePowerFourierWindows
