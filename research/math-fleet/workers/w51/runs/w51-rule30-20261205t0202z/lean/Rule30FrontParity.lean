import Rule30TwoFronts
import Rule30DecoderEndpoints

/-! The two outer discrepancies of a finite cone are related by the gate colors along its inward eastern diagonal. -/

namespace W51.TwoFronts

open W51.ForcedEast W51.WestInverse

private abbrev ctrace (T : ℕ) (m : ℕ) := Rule30.centerColumn (T+m)
private abbrev east0 (T : ℕ) (i : ℕ) := Rule30.state T ((i+1 : ℕ) : ℤ)
private abbrev eone (T : ℕ) (m : ℕ) := Rule30.state (T+m) 1

private theorem xor_gate (a b e f l r : Bool)
    (h : xor l r = xor (xor b b) (xor (a || e) (a || f))) :
    l ≠ r ↔ a = false ∧ e ≠ f := by
  revert h
  cases a <;> cases b <;> cases e <;> cases f <;> cases l <;> cases r <;> decide

/-- If the first k eastern cells and k+2 center samples are equal, a
western discrepancy at distance k+1 occurs exactly when the eastern
endpoints at that distance differ and the entire fastest inward route,
including its receiving center at the last tick, is white. -/
theorem paired_endpoint_iff (T U k : ℕ)
    (hc : ∀ m ≤ k+1, Rule30.centerColumn (T+m) = Rule30.centerColumn (U+m))
    (he : ∀ i : ℕ, 0 < i → i ≤ k → Rule30.state T (i : ℤ) = Rule30.state U (i : ℤ)) :
    (Rule30.state T (-((k+1 : ℕ) : ℤ)) ≠ Rule30.state U (-((k+1 : ℕ) : ℤ))) ↔
      Rule30.centerColumn (T+k) = false ∧
      Rule30.state T ((k+1 : ℕ) : ℤ) ≠ Rule30.state U ((k+1 : ℕ) : ℤ) ∧
      ∀ m r : ℕ, m + r + 1 = k → Rule30.state (T+m) ((r+1 : ℕ) : ℤ) = false := by
  have hshort (m : ℕ) (hm : m ≤ k) : ctrace T m = ctrace U m := hc m (by omega)
  have hes (m : ℕ) (hm : m < k) : eone T m = eone U m :=
    eastern_window T U k hshort he m hm
  have hx := decoder_endpoint_xor (ctrace T) (eone T) (ctrace U) (eone U) k 0
    (fun m hm => hshort m (by omega)) (fun m hm => hes m (by omega))
  have hvT : decode (ctrace T) (eone T) (k+1) 0 = Rule30.state T (-((k+1 : ℕ) : ℤ)) :=
    decode_true T (k+1) 0
  have hvU : decode (ctrace U) (eone U) (k+1) 0 = Rule30.state U (-((k+1 : ℕ) : ℤ)) :=
    decode_true U (k+1) 0
  simp only [Nat.zero_add, hvT, hvU] at hx
  rw [← hshort k (Nat.le_refl _), ← (show ctrace T (k+1) = ctrace U (k+1) from hc _ (Nat.le_refl _))] at hx
  have hmask := xor_gate _ _ _ _ _ _ hx
  have hw (u : ℕ) (_ : 0 < u) (hu : u ≤ 0+k) : ctrace T u = ctrace U u :=
    hc u (by omega)
  have hstart (i : ℕ) (hi : i < 0+1+k) :
      east (ctrace T) (east0 T) 0 i = east (ctrace U) (east0 U) 0 i := by
    cases i with
    | zero => exact hc 0 (by omega)
    | succ i => exact he (i+1) (by omega) (by omega)
  have hp := fastest_inward_iff (ctrace T) (ctrace U) (east0 T) (east0 U) 0 k 0 hw hstart
  simp only [Nat.zero_add, Nat.one_add, Nat.succ_eq_add_one] at hp
  have value (S m j : ℕ) :
      east (ctrace S) (east0 S) m j = Rule30.state (S+m) (j : ℤ) :=
    canonical_restart S m j
  have hfirst : FirstAt (east (ctrace T) (east0 T) k) (east (ctrace U) (east0 U) k) 1 ↔
      eone T k ≠ eone U k := by
    constructor
    · intro h
      simpa only [value, Nat.cast_one] using h.2
    · intro diff
      constructor
      · intro j hj
        have hz : j = 0 := by omega
        subst j
        simpa only [east_zero] using hshort k (Nat.le_refl _)
      · simpa only [value, Nat.cast_one] using diff
  constructor
  · intro west
    obtain ⟨black, eastdiff⟩ := hmask.mp west
    obtain ⟨corner, gates⟩ := hp.mp (hfirst.mpr eastdiff)
    exact ⟨black, corner.2, fun m r hr => by simpa only [value] using gates m r hr⟩
  · rintro ⟨center, corner, gates⟩
    apply hmask.mpr
    refine ⟨center, hfirst.mp (hp.mpr ⟨⟨?_,corner⟩,?_⟩)⟩
    · intro i hi
      exact hstart i (by omega)
    · intro m r hr
      simpa only [value] using gates m r hr

end W51.TwoFronts
