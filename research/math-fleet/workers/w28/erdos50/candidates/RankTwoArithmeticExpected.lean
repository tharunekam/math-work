import Mathlib

/-- Independent guard for the odd-prime margin and the nine actual proper-divisor claims. -/
def W28Expected : Prop :=
  (∀ (a b c d : Bool) (q : ℕ),
    let D : ℕ := (if a then 5 else 1) * (if b then 17 else 1) *
      (if c then 257 else 1) * (if d then 65537 else 1)
    let H : ℕ := (if a then 4 else 1) * (if b then 16 else 1) *
      (if c then 256 else 1) * (if d then 65536 else 1)
    let L : ℚ :=
      if q % 3 = 1 then 1/(3*((q:ℚ)-1))
      else (2*(q:ℚ)+1)/(3*((q:ℚ)^2-1))
    q.Prime → q ≠ 2 → q ∣ 3*D+1 →
      (3*(D:ℚ)+1)/(4*(D:ℚ)) + 15808/50135805 ≤ (H:ℚ)/(D:ℚ)*(1-L)) ∧
  (∀ j : ℕ, 5 ≤ j → j ≤ 13 →
    ∃ d : ℕ, 1 < d ∧ d < 2^(2^j)+1 ∧ d ∣ 2^(2^j)+1)
