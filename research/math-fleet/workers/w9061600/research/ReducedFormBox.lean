import Mathlib

namespace Mordell82

/-- The real and irrational coefficients of (h + k√82)(b + √82)³. -/
def boxRe (b h k : ℤ) : ℤ :=
  h * (b ^ 3 + 246 * b) + 82 * k * (3 * b ^ 2 + 82)

def boxIm (b h k : ℤ) : ℤ :=
  h * (3 * b ^ 2 + 82) + k * (b ^ 3 + 246 * b)

private theorem box_shape : ∀ ai : Fin 19, ∀ bi : Fin 9,
    let a : ℤ := (ai.val : ℤ) - 9
    let b : ℤ := (bi.val : ℤ) - 4
    a ≠ 0 → 2 * |b| ≤ |a| → a ∣ b ^ 2 - 82 →
    (a = 1 ∨ a = -1) ∨ |a| = 2 ∨ |a| = 3 ∨ |a| = 6 ∨
      (|a| = 9 ∧ (b = 1 ∨ b = -1)) := by
  decide +kernel

private theorem no_square_mod (m : ℕ) [NeZero m] (n h : ℤ)
    (obs : ∀ u : ZMod m, u ^ 2 ≠ (n : ZMod m)) (e : h ^ 2 = n) : False := by
  apply obs (h : ZMod m)
  simpa only [Int.cast_pow] using congrArg (fun z : ℤ => (z : ZMod m)) e

private theorem no_three (h k : ℤ)
    (e : h ^ 2 = 82 * k ^ 2 + 27 ∨ h ^ 2 = 82 * k ^ 2 - 27) : False := by
  have obs : ∀ u v : ZMod 8, u ^ 2 ≠ 82 * v ^ 2 + 27 ∧ u ^ 2 ≠ 82 * v ^ 2 - 27 := by
    decide +kernel
  rcases e with e | e
  · apply (obs (h : ZMod 8) (k : ZMod 8)).1
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : ZMod 8)) e
  · apply (obs (h : ZMod 8) (k : ZMod 8)).2
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z : ZMod 8)) e

private theorem no_six (h k : ℤ)
    (e : h ^ 2 = 82 * k ^ 2 + 216 ∨ h ^ 2 = 82 * k ^ 2 - 216) : False := by
  have obs : ∀ u : ZMod 41, u ^ 2 ≠ 216 ∧ u ^ 2 ≠ -216 := by decide +kernel
  have hz : (82 : ZMod 41) = 0 := by decide +kernel
  rcases e with e | e
  · apply (obs (h : ZMod 41)).1
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, hz, zero_mul, zero_add]
      using congrArg (fun z : ℤ => (z : ZMod 41)) e
  · apply (obs (h : ZMod 41)).2
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hz, zero_mul, zero_sub]
      using congrArg (fun z : ℤ => (z : ZMod 41)) e

private theorem no_two (h K : ℤ) (hK₀ : 0 ≤ K) (hK₆ : K ≤ 6)
    (e : h ^ 2 = 82 * K ^ 2 + 8 ∨ h ^ 2 = 82 * K ^ 2 - 8) : False := by
  interval_cases K <;> rcases e with e | e
  · exact no_square_mod 3 (8) h (by decide +kernel) e
  · exact no_square_mod 5 (-8) h (by decide +kernel) (by norm_num at e; exact e)
  · exact no_square_mod 4 (90) h (by decide +kernel) e
  · exact no_square_mod 3 (74) h (by decide +kernel) e
  · exact no_square_mod 9 (336) h (by decide +kernel) e
  · exact no_square_mod 3 (320) h (by decide +kernel) e
  · exact no_square_mod 3 (746) h (by decide +kernel) e
  · exact no_square_mod 4 (730) h (by decide +kernel) e
  · exact no_square_mod 9 (1320) h (by decide +kernel) e
  · exact no_square_mod 3 (1304) h (by decide +kernel) e
  · exact no_square_mod 4 (2058) h (by decide +kernel) e
  · exact no_square_mod 3 (2042) h (by decide +kernel) e
  · exact no_square_mod 3 (2960) h (by decide +kernel) e
  · exact no_square_mod 11 (2944) h (by decide +kernel) e

private theorem nine_norm (h K : ℤ) (hK₀ : 0 ≤ K) (hK₆ : K ≤ 6)
    (e : h ^ 2 = 82 * K ^ 2 + 729 ∨ h ^ 2 = 82 * K ^ 2 - 729) :
    (K = 0 ∧ h ^ 2 = 729) ∨ (K = 3 ∧ h ^ 2 = 9) := by
  interval_cases K <;> rcases e with e | e
  · exact Or.inl ⟨rfl, e⟩
  · exfalso; exact no_square_mod 4 (-729) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 4 (811) h (by decide +kernel) e
  · exfalso; exact no_square_mod 5 (-647) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 5 (1057) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (-401) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 4 (1467) h (by decide +kernel) e
  · exact Or.inr ⟨rfl, e⟩
  · exfalso; exact no_square_mod 11 (2041) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (583) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (2779) h (by decide +kernel) e
  · exfalso; exact no_square_mod 7 (1321) h (by decide +kernel) e
  · exfalso; exact no_square_mod 7 (3681) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (2223) h (by decide +kernel) e

private theorem signs {z t : ℤ} (e : |z| = t) : z = t ∨ z = -t := by
  rcases le_or_gt 0 z with hz | hz
  · exact Or.inl ((abs_of_nonneg hz).symm.trans e)
  · rw [abs_of_neg hz] at e
    exact Or.inr (by omega)

private theorem square_signs {z t : ℤ} (e : z ^ 2 = t ^ 2) : z = t ∨ z = -t := by
  have hz : (z - t) * (z + t) = 0 := by nlinarith only [e]
  rcases mul_eq_zero.mp hz with eqn | eqn <;> omega

private theorem nine_divisor (a b h k : ℤ) (ha : a = 9 ∨ a = -9) (hb : b = 1 ∨ b = -1)
    (hs : (k = 0 ∧ (h = 27 ∨ h = -27)) ∨
          ((k = 3 ∨ k = -3) ∧ (h = 3 ∨ h = -3)))
    (hi : a ^ 3 ∣ boxIm b h k) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hs with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    revert hi <;> decide +kernel

theorem reduced_form_box (a b h k : ℤ)
    (ha : a ≠ 0) (ha9 : |a| ≤ 9) (hb : 2 * |b| ≤ |a|)
    (hd : a ∣ b ^ 2 - 82) (hk : |k| ≤ 6) (hh : |h| ≤ 61)
    (hn : |h ^ 2 - 82 * k ^ 2| = |a ^ 3|)
    (hr : a ^ 3 ∣ boxRe b h k) (hi : a ^ 3 ∣ boxIm b h k) :
    a = 1 ∨ a = -1 := by
  clear hh hr
  have ba := abs_le.mp ha9
  have bb : |b| ≤ 4 := by omega
  have bb' := abs_le.mp bb
  let ai : Fin 19 := ⟨(a + 9).toNat, by omega⟩
  let bi : Fin 9 := ⟨(b + 4).toNat, by omega⟩
  have ea : (ai.val : ℤ) - 9 = a := by dsimp [ai]; omega
  have eb : (bi.val : ℤ) - 4 = b := by dsimp [bi]; omega
  have shape := box_shape ai bi
  try dsimp only at shape
  rw [ea, eb] at shape
  have hN : h ^ 2 = 82 * |k| ^ 2 + |a| ^ 3 ∨ h ^ 2 = 82 * |k| ^ 2 - |a| ^ 3 := by
    simp only [sq_abs]
    rw [abs_pow] at hn
    rcases signs hn with e | e
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases shape ha hb hd with yes | h₂ | h₃ | h₆ | ⟨h₉, hb₉⟩
  · exact yes
  · exfalso
    apply no_two h |k| (abs_nonneg _) hk
    simpa only [h₂, show (2 : ℤ) ^ 3 = 8 by decide] using hN
  · exfalso
    apply no_three h |k|
    simpa only [h₃, show (3 : ℤ) ^ 3 = 27 by decide] using hN
  · exfalso
    apply no_six h |k|
    simpa only [h₆, show (6 : ℤ) ^ 3 = 216 by decide] using hN
  · exfalso
    have e := nine_norm h |k| (abs_nonneg _) hk (by
      simpa only [h₉, show (9 : ℤ) ^ 3 = 729 by decide] using hN)
    apply nine_divisor a b h k (signs h₉) hb₉ _ hi
    rcases e with ⟨eK, eH⟩ | ⟨eK, eH⟩
    · exact Or.inl ⟨by rcases signs eK with v | v <;> omega,
        square_signs (t := 27) eH⟩
    · exact Or.inr ⟨signs eK,
        square_signs (t := 3) eH⟩

end Mordell82
