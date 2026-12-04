import BoseFourierRuler
import WindowApplication
import IntervalCharacter

/-! A lower bound for the actual Sidon maximum inside prime-power square gaps. -/

namespace W38.PrimePowerFourierWindows

theorem prime_power_gap_gain (p k r : ℕ) (hp : p.Prime) (hk : k ≠ 0)
    (hq : 2 < p^k) (hshort : 6 * (r * p^k) ≤ (p^k)^2 - 1) :
    let b := p^k
    let M := b^2-1
    (M : ℝ) * ((b : ℝ)-r) + r*((b : ℝ)*Real.sqrt b/2-1) ≤
      (M : ℝ) * (Finset.maxSidonSubsetCard (Finset.Icc 1 (M-r*b)) : ℝ) := by
  let b := p^k
  let M := b^2-1
  change 2 < b at hq
  change 6 * (r*b) ≤ M at hshort
  have htwo : 2 ≤ b := by omega
  have hb2 : 4 ≤ b^2 := by simpa only [pow_two] using Nat.mul_le_mul htwo htwo
  have hM : 1 < M := by dsimp [M]; omega
  letI : NeZero M := ⟨by omega⟩
  letI : Fact (1 < M) := ⟨hM⟩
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

end W38.PrimePowerFourierWindows
