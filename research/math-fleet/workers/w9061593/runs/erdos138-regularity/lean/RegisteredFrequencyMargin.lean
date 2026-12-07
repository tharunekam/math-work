import RegisteredMultifreiman
import FreimanDensityScale

namespace E138Regularity.Higher
open E138Regularity E138Regularity.Cubic OMA.E138Regularity

noncomputable def frequencyReciprocal (b : ℕ) : ℝ := ((2:ℝ)^b)⁻¹

private theorem freq_pos (a : ℕ) : 0 < frequencyReciprocal a := by
  dsimp [frequencyReciprocal]
  positivity

private theorem freq_add (a b : ℕ) : frequencyReciprocal (a+b)=frequencyReciprocal a*frequencyReciprocal b := by
  simp only [frequencyReciprocal,pow_add,mul_inv_rev]
  ring

private theorem freq_mul (a b : ℕ) : frequencyReciprocal (a*b)=(frequencyReciprocal a)^b := by
  simp only [frequencyReciprocal,pow_mul,inv_pow]

private theorem freq_succ (b : ℕ) : frequencyReciprocal (b+1)=frequencyReciprocal b/2 := by
  rw [freq_add]
  simp only [frequencyReciprocal,pow_one,div_eq_mul_inv]

private theorem freq_antitone {a b : ℕ} (le : a ≤ b) : frequencyReciprocal b ≤ frequencyReciprocal a := by
  unfold frequencyReciprocal
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) le)

private theorem frequency_step_lower {b : ℕ} {α η : ℝ} (ha : frequencyReciprocal b ≤ α)
    (he : frequencyReciprocal (b+1) ≤ η) :
    frequencyReciprocal (1063*b+1355) ≤ coordinateMass α η := by
  let g := frequencyReciprocal (b+1)
  have g0 : 0 ≤ g := (freq_pos _).le
  have hg : g ≤ α/2 := by
    dsimp [g]
    rw [freq_succ]
    linarith only [ha]
  have hm : g ≤ min η (α/2) := le_min he hg
  have den : (3:ℝ)*2^290 ≤ 2^292 := by norm_num
  have powid : frequencyReciprocal (1063*b+1355) = g^1063/(2:ℝ)^292 := by
    rw [show 1063*b+1355=(b+1)*1063+292 by omega,freq_add,freq_mul]
    rfl
  rw [powid]
  unfold coordinateMass
  calc
    _ ≤ g^1063/(3*(2:ℝ)^290) :=
      div_le_div_of_nonneg_left (pow_nonneg g0 _) (by positivity) den
    _ = g * (g^1062/(3*(2:ℝ)^290)) := by ring
    _ ≤ α/2*((min η (α/2))^1062/(3*(2:ℝ)^290)) := by
      gcongr

/-- The exact real density retained by the Freiman pruning is at least
2^(-b_m), with b_m the explicit integer recurrence. -/
theorem trimmed_frequency_binary_floor (B m : ℕ) :
    frequencyReciprocal (freimanDensityExponent B m) ≤
      trimmedMass ((frequencyReciprocal B)^8/2)
        ((frequencyReciprocal B)^8*(frequencyReciprocal B/2)^10000) m := by
  induction m with
  | zero =>
    change frequencyReciprocal (10008*B+10000) ≤ _
    rw [show 10008*B+10000=B*8+(B+1)*10000 by omega,freq_add,freq_mul,freq_mul,freq_succ]
    exact le_rfl
  | succ m ih =>
    apply frequency_step_lower ih
    rw [← freq_mul,← freq_succ]
    exact freq_antitone (by have := (freiman_exponent_floor B m).1; omega)

/-- Every coordinate can be imposed simultaneously within the full
registered step-gain scale. -/
theorem registered_trimmed_frequency_density (k m : ℕ) (hm : m ≤ k) :
    stepGain k ≤ trimmedMass ((derivativeDelta k)^8/2)
      ((derivativeDelta k)^8*(derivativeDelta k/2)^10000) m := by
  let B := 2^(2*k+8)
  have cap := freiman_exponent_fits_registered k m hm
  have low := trimmed_frequency_binary_floor B m
  have h := (freq_antitone cap).trans low
  exact h

end E138Regularity.Higher
