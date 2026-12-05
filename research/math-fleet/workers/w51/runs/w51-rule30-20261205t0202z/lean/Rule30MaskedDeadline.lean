import Rule30FiniteDeadline

/-! The function `maskedDefect` in @desenyon's Rule 30 root reduction R1
uses the center bit OR its eastern neighbor. Here the same observation
separates two singleton restarts before the later age, using a finite
western decoder and the sharp western edge. -/

namespace W51.MixedClock

open W51.WestInverse W51.Rule30Strip

private theorem masked_local (c e c' e' : ℕ → Bool) (K d s : ℕ)
    (clock : ∀ i ≤ K, c i = c' i)
    (mask : ∀ i < K, (c i || e i) = (c' i || e' i)) (bound : s+d ≤ K) :
    decode c e d s = decode c' e' d s := by
  induction d using Nat.strong_induction_on generalizing s with
  | h d ih =>
    cases d with
    | zero => exact clock s (by omega)
    | succ d =>
      cases d with
      | zero =>
        change xor (c (s+1)) (c s || e s) = xor (c' (s+1)) (c' s || e' s)
        rw [clock (s+1) (by omega), mask s (by omega)]
      | succ k =>
        rw [decode_two c e k s, decode_two c' e' k s,
          ih (k+1) (by omega) (s+1) (by omega), ih (k+1) (by omega) s (by omega),
          ih k (by omega) s (by omega)]

/-- Matching center samples through tick U force the masked eastern
outputs to split strictly before U. -/
theorem masked_distinguishes_before (T U : ℕ) (ages : T < U)
    (clock : ∀ k ≤ U, Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k)) :
    ∃ k < U, (Rule30.centerColumn (T+k) || Rule30.state (T+k) 1) ≠
      (Rule30.centerColumn (U+k) || Rule30.state (U+k) 1) := by
  classical
  by_contra missing
  have mask (k : ℕ) (hk : k < U) :
      (Rule30.centerColumn (T+k) || Rule30.state (T+k) 1) =
      (Rule30.centerColumn (U+k) || Rule30.state (U+k) 1) :=
    Classical.byContradiction fun bad => missing ⟨k,hk,bad⟩
  let C (a t : ℕ) := Rule30.centerColumn (a+t)
  let E (a t : ℕ) := Rule30.state (a+t) 1
  have h := masked_local (C T) (E T) (C U) (E U) U U 0 clock mask (by omega)
  have opposite : Rule30.state T (-(U : ℤ)) = Rule30.state U (-(U : ℤ)) :=
    (decode_true T U 0).symm.trans (h.trans (decode_true U U 0))
  rw [left_exterior T (-(U : ℤ)) (by omega), left_edge U] at opposite
  cases opposite

theorem masked_distinguishes (T U : ℕ) (ages : T < U)
    (clock : ∀ k : ℕ, Rule30.centerColumn (T+k) = Rule30.centerColumn (U+k)) :
    ∃ k : ℕ, (Rule30.centerColumn (T+k) || Rule30.state (T+k) 1) ≠
      (Rule30.centerColumn (U+k) || Rule30.state (U+k) 1) := by
  obtain ⟨k,_,bad⟩ := masked_distinguishes_before T U ages (fun k _ => clock k)
  exact ⟨k,bad⟩

end W51.MixedClock
