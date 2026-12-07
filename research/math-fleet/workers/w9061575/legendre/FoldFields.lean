import FoldRank

namespace A257926Finite.Legendre.FoldFields

private theorem shortFacts : Machine.Facts ShortPi.inclusive := by
  rw [show ShortPi.inclusive = fixedCellPi from funext ShortPi.correct]
  exact fixedCellFacts

/-- Store the 21-bit result only when the immediate terminal formula is unavailable. -/
def number (data : ℕ → ℕ) (x j : ℕ) : ℕ :=
  (Machine.fixedTerminal ShortPi.inclusive j (x/cutoff (j+1))).getD (data j)

def matches (data : ℕ → ℕ) (x j : ℕ) : Bool :=
  let y := x/cutoff (j+1)
  match Machine.fixedTerminal ShortPi.inclusive j y with
  | some _ => true
  | none => decide (FoldRank.eval ShortPi.inclusive 3 j y = some (data j))

theorem sound {data : ℕ → ℕ} {x j : ℕ} (hx : x < Machine.xBound) (hj : j < 1868)
    (h : matches data x j = true) : FoldRank.child x j = number data x j := by
  have hy := lt_of_le_of_lt (Nat.div_le_self x (cutoff (j+1))) hx
  cases he : Machine.fixedTerminal ShortPi.inclusive j (x/cutoff (j+1)) with
  | some u =>
    simpa only [FoldRank.child,number,he,Option.getD_some] using
      (Machine.fixedTerminal_spec shortFacts hj hy he)
  | none =>
    have ht : FoldRank.eval ShortPi.inclusive 3 j (x/cutoff (j+1)) = some (data j) := by
      simpa [matches,he] using h
    simpa [FoldRank.child,number,he] using FoldRank.eval_sound shortFacts 3 hj hy ht

theorem sum_congr (f g : ℕ → ℕ) (s n : ℕ)
    (h : ∀ j, s ≤ j → j < s+n → f j = g j) :
    FoldRank.sumRange f s n = FoldRank.sumRange g s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FoldRank.sumRange f s n + f (s+n) = FoldRank.sumRange g s n + g (s+n)
    rw [ih (fun j hj hl => h j hj (by omega)),h (s+n) (by omega) (by omega)]

abbrev Evidence (data : ℕ → ℕ) (x s n v : ℕ) :=
  x < Machine.xBound ∧ s+n ≤ 1868 ∧ allOK (matches data x) n s = true ∧
    FoldRank.sumRange (number data x) s n = v

theorem tested (data : ℕ → ℕ) {x s n v : ℕ} (h : Evidence data x s n v) : FoldRank.Packet x s n v := by
  obtain ⟨hx,hi,checks,hv⟩ := h
  exact (sum_congr (FoldRank.child x) (number data x) s n (fun j hs hj =>
    sound hx (by omega) (getOK n s j hs (by omega) checks))).trans hv

theorem extend (data : ℕ → ℕ) {x s u : ℕ} (n v : ℕ) (prev : FoldRank.Packet x 0 s u)
    (h : Evidence data x s n v) : FoldRank.Packet x 0 (s+n) (u+v) := by
  have right := tested data h
  exact FoldRank.combine prev (by simpa only [Nat.zero_add] using right)

end A257926Finite.Legendre.FoldFields
