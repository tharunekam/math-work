import Rule30SixWindow

/-! # Period alignment for the two fourteen-tick motifs

Two black cells separated by four ticks occur precisely at block starts.
The next tick recovers the selector, giving both directions of the
eventual-period correspondence.
-/

namespace W51.MixedClock.Alignment

/-- Binary encoding with nine white ticks after each five-tick motif. -/
def blocks (sel : ℕ → Bool) (t : ℕ) : Bool := symbol (sel (t / 14)) (t % 14)

private theorem black_support {m : Bool} {j : ℕ} (h : symbol m j = true) : j ≤ 4 := by
  by_contra! large
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j = k + 5 := ⟨j - 5, by omega⟩
  subst j
  change false = true at h
  contradiction

/-- The selector-independent pair of black ticks recognizes the block boundary. -/
theorem boundary_iff (sel : ℕ → Bool) (t : ℕ) :
    (blocks sel t = true ∧ blocks sel (t+4) = true) ↔ t % 14 = 0 := by
  constructor
  · rintro ⟨h₀, h₄⟩
    have a : t % 14 ≤ 4 := black_support h₀
    have b : (t+4) % 14 ≤ 4 := black_support h₄
    omega
  · intro h
    have e : (t+4) % 14 = 4 := by omega
    simp only [blocks, h, e, symbol, and_self]

private theorem read_selector (sel : ℕ → Bool) (b : ℕ) : blocks sel (14*b+1) = sel b := by
  have hm : (14*b+1) % 14 = 1 := by omega
  have hd : (14*b+1) / 14 = b := by omega
  simp only [blocks, hm, hd, symbol]

/-- Every eventual period of the encoding is fourteen times an eventual period of the selector. -/
theorem period_aligns (sel : ℕ → Bool) (N P : ℕ)
    (hc : ∀ t, N ≤ t → blocks sel (t+P) = blocks sel t) :
    ∃ d, P = 14*d ∧ ∀ b, N ≤ 14*b+1 → sel (b+d) = sel b := by
  have first := (boundary_iff sel (14*N)).mpr (by omega)
  have h₀ := (hc (14*N) (by omega)).trans first.1
  have h₄ := (hc (14*N+4) (by omega)).trans first.2
  have next : (14*N+P) % 14 = 0 := (boundary_iff sel (14*N+P)).mp
    ⟨h₀, by simpa only [show 14*N+P+4 = 14*N+4+P by omega] using h₄⟩
  have hp : P = 14 * (P / 14) := by omega
  refine ⟨P/14, hp, ?_⟩
  intro b hb
  have h := hc (14*b+1) hb
  have shift : 14*b+1+P = 14*(b+P/14)+1 := by omega
  rw [shift, read_selector, read_selector] at h
  exact h

/-- An eventual selector period d encodes to an eventual clock period 14d. -/
theorem period_encodes (sel : ℕ → Bool) (B d : ℕ)
    (hs : ∀ b, B ≤ b → sel (b+d) = sel b) (t : ℕ) (ht : 14*B ≤ t) :
    blocks sel (t+14*d) = blocks sel t := by
  have hm : (t+14*d) % 14 = t % 14 := by omega
  have hd : (t+14*d) / 14 = t / 14 + d := by omega
  simp only [blocks, hm, hd, hs (t/14) (by omega)]

/-- The full correspondence of eventual periods, including period zero. -/
theorem eventual_period_iff (sel : ℕ → Bool) (P : ℕ) :
    (∃ N : ℕ, ∀ t, N ≤ t → blocks sel (t+P) = blocks sel t) ↔
      ∃ d B : ℕ, P = 14*d ∧ ∀ b, B ≤ b → sel (b+d) = sel b := by
  constructor
  · rintro ⟨N, h⟩
    obtain ⟨d, hd, hs⟩ := period_aligns sel N P h
    exact ⟨d, N, hd, fun b hb => hs b (by omega)⟩
  · rintro ⟨d, B, rfl, h⟩
    exact ⟨14*B, period_encodes sel B d h⟩

end W51.MixedClock.Alignment
