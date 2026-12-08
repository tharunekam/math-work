import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2
import Mathlib

namespace SierpinskiCompositeFactorProducts

def Decomposes (p : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    5 * x * y * z = p * (y * z + x * z + x * y)

theorem family25 (t : ℕ) : Decomposes (1625 * t + 1496) := by
  let b := 4094 * t + 3769
  let c := t + 1
  let p := 1625 * t + 1496
  refine ⟨325 * b * 1 * p, 325 * c * 1, b * c * 1, ?_, ?_, ?_, ?_⟩
  · dsimp [b, p]; positivity
  · dsimp [c]; positivity
  · dsimp [b, c]; positivity
  · dsimp [b, c, p]; ring

/-- If 25 divides (p+4)/5, a fixed type I representation suffices in this branch. -/
theorem cut25 {p : ℕ} (houter : p % 13 = 1) (h5 : p % 5 = 1)
    (hd : 25 ∣ (p + 4) / 5) : Decomposes p := by
  obtain ⟨k, hk⟩ := hd
  have he : p + 4 = 125 * k := by omega
  have hinner : p ≡ 1496 [MOD 125] := by
    have hh : p + 125 * 1 = 121 + 125 * k := by omega
    change p % 125 = 121
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n : ℕ => n % 125) hh
  have hs : p ≡ 1496 [MOD 13] := houter
  have hcode : p % 1625 = 1496 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (13 : ℕ).Coprime 125)).mp ⟨hs, hinner⟩
  have hp : p = 1625 * (p / 1625) + 1496 := by omega
  rw [hp]
  exact family25 _

theorem family545 (t : ℕ) : Decomposes (35425 * t + 32696) := by
  let b := 18394 * t + 16977
  let c := t + 1
  let p := 35425 * t + 32696
  refine ⟨1417 * b * 5 * p, 1417 * c * 5, b * c * 5, ?_, ?_, ?_, ?_⟩
  · dsimp [b, p]; positivity
  · dsimp [c]; positivity
  · dsimp [b, c]; positivity
  · dsimp [b, c, p]; ring

/-- If 545 divides (p+4)/5, a fixed type I representation suffices in this branch. -/
theorem cut545 {p : ℕ} (houter : p % 13 = 1) (h5 : p % 5 = 1)
    (hd : 545 ∣ (p + 4) / 5) : Decomposes p := by
  obtain ⟨k, hk⟩ := hd
  have he : p + 4 = 2725 * k := by omega
  have hinner : p ≡ 32696 [MOD 2725] := by
    have hh : p + 2725 * 1 = 2721 + 2725 * k := by omega
    change p % 2725 = 2721
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n : ℕ => n % 2725) hh
  have hs : p ≡ 32696 [MOD 13] := houter
  have hcode : p % 35425 = 32696 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (13 : ℕ).Coprime 2725)).mp ⟨hs, hinner⟩
  have hp : p = 35425 * (p / 35425) + 32696 := by omega
  rw [hp]
  exact family545 _

theorem family2545 (t : ℕ) : Decomposes (801675 * t + 738046) := by
  let b := 2020094 * t + 1859759
  let c := t + 1
  let p := 801675 * t + 738046
  refine ⟨160335 * b * 1 * p, 160335 * c * 1, b * c * 1, ?_, ?_, ?_, ?_⟩
  · dsimp [b, p]; positivity
  · dsimp [c]; positivity
  · dsimp [b, c]; positivity
  · dsimp [b, c, p]; ring

/-- If 2545 divides (p+4)/5, a fixed type I representation suffices in this branch. -/
theorem cut2545 {p : ℕ} (houter : p % 63 = 1) (h5 : p % 5 = 1)
    (hd : 2545 ∣ (p + 4) / 5) : Decomposes p := by
  obtain ⟨k, hk⟩ := hd
  have he : p + 4 = 12725 * k := by omega
  have hinner : p ≡ 738046 [MOD 12725] := by
    have hh : p + 12725 * 1 = 12721 + 12725 * k := by omega
    change p % 12725 = 12721
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n : ℕ => n % 12725) hh
  have hs : p ≡ 738046 [MOD 63] := houter
  have hcode : p % 801675 = 738046 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (63 : ℕ).Coprime 12725)).mp ⟨hs, hinner⟩
  have hp : p = 801675 * (p / 801675) + 738046 := by omega
  rw [hp]
  exact family2545 _

end SierpinskiCompositeFactorProducts
