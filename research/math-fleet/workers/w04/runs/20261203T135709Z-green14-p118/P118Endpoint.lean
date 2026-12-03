import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-!
The endpoint transfer below specializes the previously checked W04 Green14
foundation to the registered p = 118 child. The extension argument was adapted
from the canonical PR 118 foundation. This conditional helper is not a solution
of H2: its BoardObstruction premise still requires a checked certificate.
-/

namespace Green14P118

def MonochromaticAP (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def BoardObstruction : Prop :=
  ∀ c : Nat → Bool, c 118 = true → c 217 = true →
    (∀ i : Nat, 108 ≤ i → i < 118 → c i = false) → MonochromaticAP c

theorem endpoint118 (at118 : BoardObstruction) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro r mid picked gap noRed noBlue
  by_contra hcon
  obtain ⟨ext, hext⟩ : ∃ e : Nat → Bool, ∀ i,
      e i = if h : i < 217 then r ⟨i, h⟩ else decide (i = 217) :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ i, i < 217 → r (Fin.ofNat 217 i) = ext i := by
    intro i h
    have e : (Fin.ofNat 217 i : Fin 217) = ⟨i, h⟩ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt h])
    rw [e, hext]
    simp [h]
  have redP : ext 118 = true := (hc 118 (by decide)).symm.trans picked
  have e217 : ext 217 = true := by rw [hext]; simp
  have blues : ∀ i : Nat, 108 ≤ i → i < 118 → ext i = false := by
    intro i loI hiI
    by_cases isMid : i = 108
    · subst i
      rw [hext]
      simpa using mid
    · have bound : i < 217 := by omega
      have h := gap ⟨i, bound⟩ (by change 108 < i; omega) hiI
      rw [hext]
      simpa [bound] using h
  obtain ⟨b, a, d, hd, hb, hall⟩ := at118 ext redP e217 blues
  cases b
  · simp only [Bool.false_eq_true, if_false] at hb hall
    by_cases hlt : a + 14 * d < 217
    · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      have tb : t.val * d ≤ 14 * d :=
        Nat.mul_le_mul_right d (Nat.le_of_lt_succ t.isLt)
      show r (Fin.ofNat 217 (a + t.val * d)) = false
      rw [hc _ (by omega)]
      exact hall t (Nat.le_of_lt_succ t.isLt)
    · have h14 := hall 14 (by decide)
      rw [show a + (14 : Fin 15).val * d = 217 by
        change a + 14 * d = 217
        omega, e217] at h14
      exact Bool.noConfusion h14
  · simp only [if_true] at hb hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    change ext (a + 0 * d) = true at h0
    change ext (a + 1 * d) = true at h1
    change ext (a + 2 * d) = true at h2
    by_cases hlt : a + 2 * d < 217
    · apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (a + 0 * d)) = true
        rw [hc _ (by omega)]
        exact h0
      · show r (Fin.ofNat 217 (a + 1 * d)) = true
        rw [hc _ (by omega)]
        exact h1
      · show r (Fin.ofNat 217 (a + 2 * d)) = true
        rw [hc _ (by omega)]
        exact h2
    · apply hcon
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (217 - (2 - 0) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 0) * d = a + 0 * d by omega]
        exact h0
      · show r (Fin.ofNat 217 (217 - (2 - 1) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 1) * d = a + 1 * d by omega]
        exact h1

end Green14P118
