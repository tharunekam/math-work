import Rule30ShortWords

/-! Four consecutive black ticks recognize one of two possible residues in
each 52-tick block. These residues contain no nonconstant three-term
arithmetic progression modulo 52, so every eventual period aligns blocks. -/

namespace W51.MixedClock.ShortWords.Periods

def clock (sel : ℕ → Bool) (t : ℕ) : Bool := symbol (sel (t / 52)) (t % 52)

def markerOffset (m : Bool) : ℕ := if m then 38 else 30

private theorem offset_le : ∀ m, markerOffset m ≤ 38 := by decide

private theorem ends_white : ∀ (m : Bool) (j : Fin 52),
    symbol m j.val = true → j.val + 3 < 52 := by decide

private theorem four_bits : ∀ (m : Bool) (j : Fin 52),
    (∀ h : Fin 4, symbol m (j.val + h.val) = true) ↔ j.val = markerOffset m := by decide

def marker (sel : ℕ → Bool) (t : ℕ) : Prop :=
  ∀ h : Fin 4, clock sel (t + h.val) = true

private theorem same_block (sel : ℕ → Bool) (t : ℕ) (h : Fin 4)
    (inside : t % 52 + 3 < 52) :
    clock sel (t + h.val) = symbol (sel (t/52)) (t % 52 + h.val) := by
  have hh := h.isLt
  have d : (t + h.val) / 52 = t / 52 := by omega
  have r : (t + h.val) % 52 = t % 52 + h.val := by omega
  simp only [clock, d, r]

/-- The four-black marker starts at offset 30 or 38 according to the selector. -/
theorem marker_iff (sel : ℕ → Bool) (t : ℕ) :
    marker sel t ↔ t % 52 = markerOffset (sel (t / 52)) := by
  let j : Fin 52 := ⟨t % 52, Nat.mod_lt _ (by decide)⟩
  constructor
  · intro marked
    have firstBlack : symbol (sel (t/52)) (t%52) = true := marked 0
    have inside := ends_white (sel (t/52)) j firstBlack
    apply (four_bits _ j).mp
    intro h
    exact (same_block sel t h inside).symm.trans (marked h)
  · intro hit
    have hle := offset_le (sel (t/52))
    have inside : t % 52 + 3 < 52 := by omega
    intro h
    exact (same_block sel t h inside).trans ((four_bits _ j).mpr hit h)

private def residue (r : ℕ) : Prop := r = 30 ∨ r = 38

private theorem marked_residue (sel : ℕ → Bool) (t : ℕ) (h : marker sel t) :
    residue (t % 52) := by
  rw [(marker_iff sel t).mp h]
  unfold residue
  cases sel (t/52) <;> decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem residue_step : ∀ u v : Fin 52, residue u.val →
    residue ((u.val + v.val) % 52) →
    residue (((u.val + v.val) % 52 + v.val) % 52) → v.val = 0 := by
  unfold residue
  decide

private theorem marker_shift (sel : ℕ → Bool) (N P t : ℕ)
    (period : ∀ x, N ≤ x → clock sel (x+P) = clock sel x)
    (late : N ≤ t) (hit : marker sel t) : marker sel (t+P) := by
  intro h
  rw [show t + P + h.val = (t + h.val) + P by omega, period _ (by omega)]
  exact hit h

private theorem read_selector (sel : ℕ → Bool) (b : ℕ) :
    clock sel (52*b+12) = sel b := by
  have d : (52*b+12)/52 = b := by omega
  have r : (52*b+12)%52 = 12 := by omega
  have read : ∀ m : Bool, symbol m 12 = m := by decide
  simp only [clock, d, r, read]

/-- An eventual clock period aligns to 52 ticks and induces an eventual selector period. -/
theorem period_aligns (sel : ℕ → Bool) (N P : ℕ)
    (period : ∀ x, N ≤ x → clock sel (x+P) = clock sel x) :
    ∃ d, P = 52*d ∧ ∀ b, N ≤ 52*b+12 → sel (b+d) = sel b := by
  let t := 52*N + markerOffset (sel N)
  have small := offset_le (sel N)
  have block : t/52 = N := by dsimp [t]; omega
  have phase : t%52 = markerOffset (sel N) := by dsimp [t]; omega
  have late : N ≤ t := by dsimp [t]; omega
  have m₀ := (marker_iff sel t).mpr (by rw [block, phase])
  have m₁ := marker_shift sel N P t period late m₀
  have m₂ := marker_shift sel N P (t+P) period (by omega) m₁
  let u : Fin 52 := ⟨t%52, Nat.mod_lt _ (by decide)⟩
  let v : Fin 52 := ⟨P%52, Nat.mod_lt _ (by decide)⟩
  have one : residue ((u.val + v.val) % 52) := by
    change residue ((t%52 + P%52) % 52)
    rw [← Nat.add_mod t P 52]
    exact marked_residue sel _ m₁
  have two : residue (((u.val + v.val) % 52 + v.val) % 52) := by
    change residue (((t%52 + P%52) % 52 + P%52) % 52)
    rw [← Nat.add_mod t P 52, ← Nat.add_mod (t+P) P 52]
    exact marked_residue sel _ m₂
  have aligned : P%52 = 0 := residue_step u v (marked_residue sel _ m₀) one two
  have hp : P = 52*(P/52) := by omega
  refine ⟨P/52, hp, ?_⟩
  intro b hb
  have h := period (52*b+12) hb
  rw [show 52*b+12+P = 52*(b+P/52)+12 by omega, read_selector, read_selector] at h
  exact h

theorem period_encodes (sel : ℕ → Bool) (B d : ℕ)
    (hs : ∀ b, B ≤ b → sel (b+d) = sel b) (t : ℕ) (ht : 52*B ≤ t) :
    clock sel (t+52*d) = clock sel t := by
  have r : (t+52*d)%52 = t%52 := by omega
  have q : (t+52*d)/52 = t/52+d := by omega
  simp only [clock, r, q, hs (t/52) (by omega)]

/-- The full eventual-period set is 52 times that of the selector, including zero. -/
theorem eventual_period_iff (sel : ℕ → Bool) (P : ℕ) :
    (∃ N : ℕ, ∀ t, N ≤ t → clock sel (t+P) = clock sel t) ↔
      ∃ d B : ℕ, P = 52*d ∧ ∀ b, B ≤ b → sel (b+d) = sel b := by
  constructor
  · rintro ⟨N, h⟩
    obtain ⟨d, hp, hs⟩ := period_aligns sel N P h
    exact ⟨d, N, hp, fun b hb => hs b (by omega)⟩
  · rintro ⟨d, B, rfl, h⟩
    exact ⟨52*B, period_encodes sel B d h⟩

end W51.MixedClock.ShortWords.Periods
