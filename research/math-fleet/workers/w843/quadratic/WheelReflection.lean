import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-! Reflection of coprime gaps in a wheel period and consequences for their centers. -/

namespace Fleet687.WheelReflection

/-- Successive integers coprime to the modulus, including the two endpoints. -/
def Gap (m a d : ℕ) : Prop :=
  a.Coprime m ∧ (a + d).Coprime m ∧
    ∀ t : ℕ, 0 < t → t < d → ¬ (a + t).Coprime m

private theorem gcd_dvd_at_opposite {m u v : ℕ} (h : m ∣ u + v) :
    u.gcd m ∣ v.gcd m := by
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u m)
  exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_left u m)).mpr
    (dvd_trans (Nat.gcd_dvd_right u m) h)

theorem coprime_iff_at_opposite {m u v : ℕ} (h : m ∣ u + v) :
    u.Coprime m ↔ v.Coprime m := by
  have same := Nat.dvd_antisymm (gcd_dvd_at_opposite h)
    (gcd_dvd_at_opposite (show m ∣ v + u by rwa [Nat.add_comm]))
  change u.gcd m = 1 ↔ v.gcd m = 1
  rw [same]

/-- Reflect both endpoints and all interior sites of a gap. -/
theorem reflect_gap {m a b d : ℕ} (axis : m ∣ a + b + d)
    (gap : Gap m a d) : Gap m b d := by
  obtain ⟨left, right, interior⟩ := gap
  have flip (s t : ℕ) (sum : s + t = d) :
      (a + s).Coprime m ↔ (b + t).Coprime m := by
    apply coprime_iff_at_opposite
    rwa [show a + s + (b + t) = a + b + d by omega]
  refine ⟨?_, ?_, ?_⟩
  · simpa using (flip d 0 (by omega)).mp right
  · apply (flip 0 d (by omega)).mp
    simpa using left
  · intro t positive shorter coprime
    exact interior (d - t) (by omega) (by omega)
      ((flip (d - t) t (by omega)).mpr coprime)

private theorem coprime_two_of_remainder {u : ℕ} (odd : u % 2 = 1) : u.Coprime 2 := by
  change u.gcd 2 = 1
  calc
    u.gcd 2 = Nat.gcd 2 u := Nat.gcd_comm _ _
    _ = (u % 2).gcd 2 := Nat.gcd_rec _ _
    _ = 1 := by rw [odd, Nat.gcd_one_left]

/-- There is a unit one or two places after every multiple of the odd half-modulus. -/
theorem unit_near_half_multiple {h c : ℕ} (odd : Nat.Coprime 2 h) (multiple : h ∣ c) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 2 ∧ (c + s).Coprime (2 * h) := by
  by_cases even : c % 2 = 0
  · refine ⟨1, by decide, by decide, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩⟩
    · exact coprime_two_of_remainder (by omega)
    · exact (Nat.add_coprime_iff_right multiple).mpr (Nat.coprime_one_left h)
  · refine ⟨2, by decide, by decide, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩⟩
    · exact coprime_two_of_remainder (by omega)
    · exact (Nat.add_coprime_iff_right multiple).mpr odd

/-- A gap of even width at least six cannot be fixed by reflection modulo twice an odd number. -/
theorem long_gap_not_centered {h a k : ℕ} (odd : Nat.Coprime 2 h) (long : 3 ≤ k)
    (gap : Gap (2 * h) a (2 * k)) : ¬ 2 * h ∣ a + a + 2 * k := by
  rintro ⟨q, eqn⟩
  have center : h ∣ a + k := by
    refine ⟨q, ?_⟩
    rw [Nat.mul_assoc] at eqn
    omega
  obtain ⟨s, pos, small, unit⟩ := unit_near_half_multiple odd center
  apply gap.2.2 (k + s) (by omega) (by omega)
  simpa only [Nat.add_assoc] using unit

/-- Every such gap has another start in the canonical period with the same width. -/
theorem long_gap_has_distinct_reflection {h a k : ℕ}
    (positive : 0 < h) (odd : Nat.Coprime 2 h) (long : 3 ≤ k)
    (gap : Gap (2 * h) a (2 * k)) :
    ∃ b : ℕ, b < 2 * h ∧ b ≠ a % (2 * h) ∧ Gap (2 * h) b (2 * k) := by
  let m := 2 * h
  let u := a + 2 * k
  let r := m - u % m
  let b := r % m
  have mp : 0 < m := by dsimp [m]; omega
  have bl : b < m := Nat.mod_lt _ mp
  have total : m ∣ u + r := by
    refine ⟨u / m + 1, ?_⟩
    have decomposition := Nat.mod_add_div u m
    have smaller := Nat.mod_lt u mp
    rw [Nat.mul_add, Nat.mul_one]
    dsimp [r]
    omega
  have axis : m ∣ a + b + 2 * k := by
    have addition : u + b ≡ u + r [MOD m] := (Nat.mod_modEq r m).add_left u
    have divisor := Nat.modEq_zero_iff_dvd.mp
      (addition.trans (Nat.modEq_zero_iff_dvd.mpr total))
    rwa [show a + b + 2 * k = u + b by dsimp [u]; omega]
  refine ⟨b, bl, ?_, reflect_gap axis gap⟩
  intro equal
  have same : a ≡ b [MOD m] := by
    change a % m = b % m
    rw [Nat.mod_eq_of_lt bl]
    exact equal.symm
  have addition : a + a + 2 * k ≡ a + b + 2 * k [MOD m] :=
    (same.add_left a).add_right (2 * k)
  exact long_gap_not_centered odd long gap
    (Nat.modEq_zero_iff_dvd.mp (addition.trans (Nat.modEq_zero_iff_dvd.mpr axis)))

end Fleet687.WheelReflection

#print axioms Fleet687.WheelReflection.coprime_iff_at_opposite
#print axioms Fleet687.WheelReflection.reflect_gap
#print axioms Fleet687.WheelReflection.unit_near_half_multiple
#print axioms Fleet687.WheelReflection.long_gap_not_centered
#print axioms Fleet687.WheelReflection.long_gap_has_distinct_reflection
