import W872TerminalUpper

/-! # Simultaneous exchanges in an interval maximizer -/

open Filter

namespace W872AugmentationUpper

open W34B3 W34Maximum W872TerminalUpper

/-- Delete at most k old labels and insert more new labels than were deleted. -/
def NoAugmentation (k N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ D ⊆ A, D.card ≤ k → ∀ E ⊆ Finset.Icc 1 N, Disjoint A E →
    D.card < E.card → ¬ IsBh ((A \ D) ∪ E) 3

theorem of_maximum {k N : ℕ} {A : Finset ℕ} (hs : A ⊆ Finset.Icc 1 N)
    (hmax : A.card = maxCard N 3) : NoAugmentation k N A := by
  classical
  intro D hD _ E hE hdisj hlt hadm
  have hkeep : A \ D ⊆ A := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hsub : (A \ D) ∪ E ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hs (hkeep h)
    · exact hE h
  have hle := card_le_maxCard hsub hadm
  have hd : Disjoint (A \ D) E := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    exact Finset.disjoint_left.mp hdisj (hkeep hx) he
  rw [Finset.card_union_of_disjoint hd, ← hmax] at hle
  have hparts := Finset.card_sdiff_add_card_eq_card hD
  omega

def ExchangeCubicUpper (weight : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N → IsBh A 3 → Terminal (weight N) N A →
    NoAugmentation k N A → (A.card : ℝ)^3 ≤ (1+ε)*(N : ℝ)

theorem uniform_iff_exchange (weight : ℕ → ℕ → ℕ) (k : ℕ) :
    W34IntervalRoot.UniformCubicUpper ↔ ExchangeCubicUpper weight k := by
  constructor
  · intro h ε he
    filter_upwards [h ε he] with N hN
    exact fun A hs hb _ _ => hN A hs hb
  · intro h ε he
    filter_upwards [h ε he] with N hN
    intro A hs hb
    obtain ⟨M, hM, hMB, hmax⟩ := exists_maximizer N 3
    obtain ⟨B, hB, hBB, hc, ht⟩ := exists_terminal (weight N) hM hMB
    have hBm : B.card = maxCard N 3 := hc.trans hmax
    have hcard : A.card ≤ B.card := by
      rw [hBm]
      exact card_le_maxCard hs hb
    have hre : (A.card : ℝ) ≤ B.card := by exact_mod_cast hcard
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hre 3).trans
      (hN B hB hBB ht (of_maximum hB hBm))

theorem root_iff_exchange (weight : ℕ → ℕ → ℕ) (k : ℕ) :
    (type_of% @Erdos241.erdos_241) ↔ ExchangeCubicUpper weight k :=
  W34VerifiedLowerBridge.root_iff_cubic_upper.trans (uniform_iff_exchange weight k)

end W872AugmentationUpper
