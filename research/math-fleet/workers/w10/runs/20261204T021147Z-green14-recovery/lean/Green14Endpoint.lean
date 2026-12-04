import Green14Search

namespace Green14Search

open Green14Packed.Sweep

/-- Verbatim native statement of the canonical r101 child. -/
def ExactH1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    r (Fin.ofNat 217 101) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def initialRed : Nat := point 101 ||| point 108 ||| point 112 ||| point 217
def initialBlue : Nat := point 109 ||| point 110 ||| point 111

def extended (r : Fin 217 → Bool) (i : Nat) : Bool :=
  if i < 217 then r (Fin.ofNat 217 i) else true

/-- A completed two-branch search on the extended board proves the source
statement. The only computational premise concerns the concrete initial masks. -/
theorem fromClosedSearch {σ : Type} (pick : σ → Nat → Nat → Option (Nat × σ))
    (sweeps depth : Nat) (hints : σ)
    (closed : visit pick sweeps depth hints initialRed initialBlue ≠ none) : ExactH1 := by
  intro r c108 c112 gap c101 noRed noBlue
  by_contra noEndpoint
  have noRed' : NoRedTriples (extended r) := by
    intro a d hd bound triple
    have ha : a < 217 := by omega
    have hmid : a + d < 217 := by omega
    have hd' : d < 217 := by omega
    have first : r (Fin.ofNat 217 a) = true := by
      simpa only [extended, if_pos ha] using triple.1
    have middle : r (Fin.ofNat 217 (a+d)) = true := by
      simpa only [extended, if_pos hmid] using triple.2.1
    by_cases hin : a + 2*d < 217
    · have last : r (Fin.ofNat 217 (a+2*d)) = true := by
        simpa only [extended, if_pos hin] using triple.2.2
      apply noRed (⟨a, ha⟩ : Fin 217) (⟨d, hd'⟩ : Fin 217) hd hin
      intro t
      change r (Fin.ofNat 217 (a + t.val * d)) = true
      have alternatives : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
      rcases alternatives with h | h | h
      · simpa only [h, Nat.zero_mul, Nat.add_zero] using first
      · simpa only [h, Nat.one_mul] using middle
      · simpa only [h] using last
    · apply noEndpoint
      refine ⟨(⟨d, by omega⟩ : Fin 109), hd, ?_⟩
      intro t
      change r (Fin.ofNat 217 (217 - (2 - t.val) * d)) = true
      have alternatives : t.val = 0 ∨ t.val = 1 := by omega
      rcases alternatives with h | h
      · have idx : 217 - (2 - t.val) * d = a := by rw [h]; omega
        rwa [idx]
      · have idx : 217 - (2 - t.val) * d = a+d := by rw [h]; omega
        rwa [idx]
  have noBlue' : NoBlueRuns (extended r) := by
    intro a d hd bound
    by_cases hin : a+14*d < 217
    · have ha : a < 217 := by omega
      have hd' : d < 217 := by omega
      by_contra noneRed
      apply noBlue (⟨a, ha⟩ : Fin 217) (⟨d, hd'⟩ : Fin 217) hd hin
      intro t
      change r (Fin.ofNat 217 (a+t.val*d)) = false
      have hmul := Nat.mul_le_mul_right d (show t.val ≤ 14 by omega)
      have small : a + t.val*d < 217 := by omega
      cases hv : r (Fin.ofNat 217 (a+t.val*d)) with
      | false => rfl
      | true => exact (noneRed ⟨t, by simpa only [extended, if_pos small] using hv⟩).elim
    · refine ⟨(14 : Fin 15), ?_⟩
      change extended r (a + 14 * d) = true
      simp only [extended, if_neg hin]
  have gray (i : Nat) (hi : 108 < i) (hi' : i < 112) : extended r i = false := by
    have h : i < 217 := by omega
    have g := gap (⟨i, h⟩ : Fin 217) hi hi'
    change (if i < 217 then r (Fin.ofNat 217 i) else true) = false
    rw [if_pos h]
    have eq : Fin.ofNat 217 i = (⟨i,h⟩ : Fin 217) := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt h
    rwa [eq]
  have red : PlaneSound 1 0 (extended r) initialRed true := by
    unfold initialRed
    apply plane_or
    · apply plane_or
      · apply plane_or
        · exact point_sound (by decide) (by change r (Fin.ofNat 217 101) = true; exact c101)
        · exact point_sound (by decide) (by change r 108 = true; exact c108)
      · exact point_sound (by decide) (by change r (Fin.ofNat 217 112) = true; exact c112)
    · exact point_sound (by decide) rfl
  have blue : PlaneSound 1 0 (extended r) initialBlue false := by
    unfold initialBlue
    exact plane_or (plane_or (point_sound (by decide) (gray 109 (by decide) (by decide)))
      (point_sound (by decide) (gray 110 (by decide) (by decide))))
      (point_sound (by decide) (gray 111 (by decide) (by decide)))
  exact closed (visit_sound pick sweeps depth (extended r) noRed' noBlue' hints
    initialRed initialBlue ⟨red, blue⟩)

end Green14Search
