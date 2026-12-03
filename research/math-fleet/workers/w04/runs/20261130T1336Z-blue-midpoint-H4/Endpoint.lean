import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-! Exact red-endpoint transfer for the two blue-midpoint cases.
The extension and terminal arithmetic are adapted from the checked gap-112
endpoint and the repository's canonical PR 118 (Apache-2.0). -/

namespace Green14BlueMidpoint

def MonochromaticAP (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def BoardObstruction (p : Nat) : Prop :=
  ∀ c : Nat → Bool, c p = true → c 217 = true →
    (∀ i : Nat, 108 ≤ i → i < p → c i = false) → MonochromaticAP c

theorem endpoint (at117 : BoardObstruction 117) (at118 : BoardObstruction 118) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro r p lo hi mid picked gap noRed noBlue
  by_contra hcon
  obtain ⟨ext, hext⟩ : ∃ e : Nat → Bool, ∀ i,
      e i = if h : i < 217 then r ⟨i, h⟩ else decide (i = 217) :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ i, i < 217 → r (Fin.ofNat 217 i) = ext i := by
    intro i h
    have e : (Fin.ofNat 217 i : Fin 217) = ⟨i, h⟩ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt h])
    rw [e, hext]; simp [h]
  have redP : ext p = true := (hc p (by omega)).symm.trans picked
  have e217 : ext 217 = true := by rw [hext]; simp
  have blues : ∀ i : Nat, 108 ≤ i → i < p → ext i = false := by
    intro i loI hiI
    by_cases isMid : i = 108
    · subst i
      rw [hext]; simpa using mid
    · have bound : i < 217 := by omega
      have h := gap ⟨i, bound⟩ (by change 108 < i; omega) hiI
      rw [hext]; simpa [bound] using h
  have forces : MonochromaticAP ext := by
    rcases (show p = 117 ∨ p = 118 by omega) with rfl | rfl
    · exact at117 ext redP e217 blues
    · exact at118 ext redP e217 blues
  obtain ⟨b, a, d, hd, hb, hall⟩ := forces
  cases b
  · -- a blue progression of length fifteen
    simp only [Bool.false_eq_true, if_false] at hb hall
    by_cases hlt : a + 14 * d < 217
    · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      have tb : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (Nat.le_of_lt_succ t.isLt)
      show r (Fin.ofNat 217 (a + t.val * d)) = false
      rw [hc _ (by omega)]
      exact hall t (Nat.le_of_lt_succ t.isLt)
    · have h14 := hall 14 (by decide)
      rw [show a + (14 : Fin 15).val * d = 217 by change a + 14 * d = 217; omega, e217] at h14
      exact Bool.noConfusion h14
  · -- a red progression of length three
    simp only [if_true] at hb hall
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
        rw [hc _ (by omega)]; exact h0
      · show r (Fin.ofNat 217 (a + 1 * d)) = true
        rw [hc _ (by omega)]; exact h1
      · show r (Fin.ofNat 217 (a + 2 * d)) = true
        rw [hc _ (by omega)]; exact h2
    · apply hcon
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (217 - (2 - 0) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 0) * d = a + 0 * d by omega]; exact h0
      · show r (Fin.ofNat 217 (217 - (2 - 1) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 1) * d = a + 1 * d by omega]; exact h1

theorem obstruction_of_endpoint (h4 : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1.H4)
    (p : Nat) (lo : 117 ≤ p) (hi : p ≤ 118) : BoardObstruction p := by
  intro c redP redEnd blue
  by_contra noAP
  let r : Fin 217 → Bool := fun i => c i.val
  have evalAt (z : Nat) (hz : z < 217) : r (Fin.ofNat 217 z) = c z := by
    change c (z % 217) = c z
    rw [Nat.mod_eq_of_lt hz]
  have mid : r 108 = false := blue 108 (by omega) (by omega)
  have first : r (Fin.ofNat 217 p) = true := (evalAt p (by omega)).trans redP
  have interval : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false := by
    intro i h1 h2
    exact blue i.val (by omega) h2
  have noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2*d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val*d.val)) = true := by
    intro a d hd hb hall
    apply noAP
    refine ⟨true, a.val, d.val, hd, ?_, ?_⟩
    · change a.val + 2*d.val < 218
      omega
    · intro t ht
      change t.val ≤ 2 at ht
      have lt3 : t.val < 3 := by omega
      have mulLe := Nat.mul_le_mul_right d.val ht
      have eq := hall ⟨t.val, lt3⟩
      change r (Fin.ofNat 217 (a.val+t.val*d.val)) = true at eq
      rw [evalAt _ (by omega)] at eq
      exact eq
  have noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14*d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val*d.val)) = false := by
    intro a d hd hb hall
    apply noAP
    refine ⟨false, a.val, d.val, hd, ?_, ?_⟩
    · change a.val + 14*d.val < 218
      omega
    · intro t ht
      change t.val ≤ 14 at ht
      have mulLe := Nat.mul_le_mul_right d.val ht
      have eq := hall t
      rw [evalAt _ (by omega)] at eq
      exact eq
  obtain ⟨d, hd, pair⟩ := h4 r p lo hi mid first interval noRed noBlue
  have bound := d.isLt
  apply noAP
  refine ⟨true, 217-2*d.val, d.val, hd, ?_, ?_⟩
  · change 217-2*d.val+2*d.val < 218
    omega
  · intro t ht
    change t.val ≤ 2 at ht
    have cases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases cases with ht0 | ht1 | ht2
    · have eq := pair 0
      change r (Fin.ofNat 217 (217-2*d.val)) = true at eq
      rw [evalAt _ (by omega)] at eq
      simpa [ht0] using eq
    · have eq := pair 1
      change r (Fin.ofNat 217 (217-1*d.val)) = true at eq
      rw [evalAt _ (by omega)] at eq
      simpa [ht1, show 217-2*d.val+d.val = 217-d.val by omega] using eq
    · simpa [ht2, show 217-2*d.val+2*d.val = 217 by omega] using redEnd

theorem endpoint_iff :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1.H4 ↔
      BoardObstruction 117 ∧ BoardObstruction 118 := by
  constructor
  · intro h
    exact ⟨obstruction_of_endpoint h 117 (by decide) (by decide),
      obstruction_of_endpoint h 118 (by decide) (by decide)⟩
  · rintro ⟨h117, h118⟩
    exact endpoint h117 h118

end Green14BlueMidpoint
