import PrimeRankInterval

/-! Apply a later rank to relative survivor counts. A common, unknown prefix
count cancels from both endpoints. -/
namespace W854.SparseRanks

theorem lower_from_difference {k a b r d : ℕ}
    (hk : 3 ≤ k) (hka : k ≤ a) (hab : a ≤ b) (anchor : r ≤ Nat.primeCounting' b)
    (window : H2SegT.Fc k (b / 2) ≤ H2SegT.Fc k (a / 2) + d) :
    r - d ≤ Nat.primeCounting' a := by
  have count := interval_le_sieve hk hka hab
  omega

/-- One table can store counts relative to any common starting value. -/
theorem lower_from_relative {k a b r start left right : ℕ}
    (hk : 3 ≤ k) (hka : k ≤ a) (hab : a ≤ b) (anchor : r ≤ Nat.primeCounting' b)
    (ha : H2SegT.Fc k (a / 2) = start + left)
    (hb : H2SegT.Fc k (b / 2) = start + right) :
    r - (right - left) ≤ Nat.primeCounting' a := by
  apply lower_from_difference hk hka hab anchor
  omega

/-- Verify increasing positions and exact differences, retaining the absolute
offset as a parameter throughout a list of concrete certified rows. -/
def verifyDeltas (delta : ℕ → ℕ → ℕ) (stop pos value : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (next, nextValue) :: tail =>
      decide (pos ≤ next ∧ next ≤ stop ∧ value + delta pos next = nextValue) &&
        verifyDeltas delta stop next nextValue tail

theorem relative_rows {F : ℕ → ℕ} {delta : ℕ → ℕ → ℕ} {stop base pos value : ℕ}
    (step : ∀ i j, i ≤ j → j ≤ stop → F j = F i + delta i j)
    (initial : F pos = base + value) (rows : List (ℕ × ℕ))
    (ok : verifyDeltas delta stop pos value rows = true) :
    ∀ r ∈ rows, F r.1 = base + r.2 := by
  induction rows generalizing pos value with
  | nil => simp
  | cons pair rest ih =>
    rcases pair with ⟨n, v⟩
    simp only [verifyDeltas, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hn, hs, hv⟩, tail⟩ := ok
    have next : F n = base + v := by
      rw [step pos n hn hs, initial, ← hv, Nat.add_assoc]
    intro r hr
    rcases List.mem_cons.mp hr with h | h
    · subst r
      exact next
    · exact ih next tail r h

end W854.SparseRanks
