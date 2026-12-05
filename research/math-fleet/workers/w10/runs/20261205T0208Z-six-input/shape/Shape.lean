import Mathlib

/-! The first two square conditions on the MO511399 shape (-4,12,23)
are incompatible for every integer parameter. -/
namespace MO511399.Shape

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private def Good (a b : ZMod 23) : Prop :=
  (a ^ 2 = 4 ∧ b ^ 2 = 1) ∨
  (a ^ 2 = 6 ∧ b ^ 2 = 8) ∨ (a ^ 2 = 12 ∧ b ^ 2 = 6)

private instance (a b : ZMod 23) : Decidable (Good a b) := by
  unfold Good
  infer_instance

private theorem undoStep :
    ∀ a b : ZMod 23, Good (13719*a - 18620*b) (13719*b - 10108*a) → Good a b := by
  decide +kernel

private theorem undoSign :
    ∀ a b : ZMod 23, Good a (-b) → Good a b := by
  decide +kernel

private theorem excludesNine :
    ∀ a b : ZMod 23, Good a b → b ^ 2 ≠ 9 := by
  decide +kernel

private theorem terminal :
    ∀ i : Fin 123, ∀ j : Fin 90,
      19*(i.val : ℤ)^2 - 35*(j.val : ℤ)^2 = 41 → i.val = 2 ∧ j.val = 1 := by
  decide +kernel

private theorem pellResidues (m : ℕ) : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → b.toNat = m →
    19*a^2 - 35*b^2 = 41 → Good (a : ZMod 23) (b : ZMod 23) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b ha hb hm hp
    by_cases small : b < 90
    · have hb2 : b^2 ≤ 89^2 := by
        nlinarith only [mul_nonneg (by omega : 0 ≤ 89-b) (by omega : 0 ≤ 89+b)]
      have ha123 : a < 123 := by
        by_contra! hn
        nlinarith only [mul_nonneg (by omega : 0 ≤ a-123) (by omega : 0 ≤ a+123), hb2, hp]
      have ht := terminal ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩
      simp only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at ht
      obtain ⟨ha2, hb1⟩ := ht hp
      have e1 : a = 2 := by omega
      have e2 : b = 1 := by omega
      subst a
      subst b
      decide +kernel
    · let u : ℤ := 13719*a - 18620*b
      let v : ℤ := 13719*b - 10108*a
      have huv : 19*u^2 - 35*v^2 = 41 := by
        dsimp [u,v]
        linear_combination hp
      have hu : 0 ≤ u := by
        by_contra! hn
        have hl : 0 ≤ 18620*b - 13719*a := by dsimp [u] at hn; omega
        have hr : 0 ≤ 18620*b + 13719*a := by omega
        nlinarith only [mul_nonneg hl hr, hp, sq_nonneg b]
      have hv₁ : v < b := by
        by_contra! hn
        have hl : 0 ≤ 13718*b - 10108*a := by dsimp [v] at hn; omega
        have hr : 0 ≤ 13718*b + 10108*a := by omega
        nlinarith only [mul_nonneg hl hr, hp, sq_nonneg b]
      have hv₂ : -b < v := by
        by_contra! hn
        have hl : 0 ≤ 10108*a - 13720*b := by dsimp [v] at hn; omega
        have hr : 0 ≤ 10108*a + 13720*b := by omega
        have hb2 : (90 : ℤ)^2 ≤ b^2 := by
          nlinarith only [mul_nonneg (by omega : 0 ≤ b-90) (by omega : 0 ≤ b+90)]
        nlinarith only [mul_nonneg hl hr, hp, hb2]
      have old : Good (u : ZMod 23) (v : ZMod 23) := by
        by_cases hv : 0 ≤ v
        · exact ih v.toNat (by omega) u v hu hv rfl huv
        · have hn : 0 ≤ -v := by omega
          have hs : 19*u^2 - 35*(-v)^2 = 41 := by simpa using huv
          have hs' := ih (-v).toNat (by omega) u (-v) hu hn rfl hs
          apply undoSign
          simpa using hs'
      apply undoStep
      simpa [u,v] using old

/-- The two prescribed affine expressions have no simultaneous integer square roots. -/
theorem noTwoSquares (n a b : ℤ) (ha : a^2 = 166635*n + 42876)
    (hb : b^2 = 10051*n + 2585) : False := by
  have h0 : ((a % 3) * (a % 3)) % 3 = 0 := by
    rw [← Int.mul_emod, ← pow_two, ha]
    omega
  have h3 : a % 3 = 0 := by
    rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h
    · exact h
    · norm_num [h] at h0
    · norm_num [h] at h0
  let t := a / 3
  have hat : a = 3*t := by dsimp [t]; omega
  have hat2 : (3*t)^2 = 166635*n + 42876 := by rw [← hat]; exact ha
  have hp : 19*t^2 - 35*b^2 = 41 := by nlinarith only [hat2,hb]
  have hpn : 19*|t|^2 - 35*|b|^2 = 41 := by simpa only [sq_abs] using hp
  have good := pellResidues (|b| : ℤ).toNat |t| |b| (abs_nonneg _) (abs_nonneg _) rfl hpn
  have hbn : |b|^2 = 10051*n + 2585 := by simpa only [sq_abs] using hb
  have hm : ((|b| : ℤ) : ZMod 23)^2 = (10051 : ZMod 23)*(n : ZMod 23)+2585 := by
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : ZMod 23)) hbn
  rw [show (10051 : ZMod 23) = 0 by decide +kernel,
      show (2585 : ZMod 23) = 9 by decide +kernel, zero_mul, zero_add] at hm
  exact excludesNine _ _ good hm

theorem noThreeSquares (n a b c : ℤ)
    (ha : a^2 = 166635*n + 42876)
    (hb : b^2 = 10051*n + 2585)
    (_hc : c^2 = 1152*n + 297) : False := noTwoSquares n a b ha hb

end MO511399.Shape

#print axioms MO511399.Shape.noThreeSquares
