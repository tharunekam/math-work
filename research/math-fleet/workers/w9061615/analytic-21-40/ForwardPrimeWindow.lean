import Init

namespace Erdos687.ShortIntervals

/-- A point lying in each sufficiently large backward interval of exponent
13/25 gives a point in the forward interval of exponent 21/40, with leading
constant one. All bounds are over natural numbers. -/
theorem forward_of_backward (P : Nat → Prop) (M : Nat)
    (backward : ∀ m, M ≤ m → ∃ p, P p ∧ p ≤ m ∧ (m - p)^25 ≤ m^13)
    (n : Nat) (start : M ≤ n) (large : 2^4280 ≤ n) :
    ∃ p, P p ∧ n < p ∧ (p - n)^40 ≤ n^21 := by
  have nz : n ≠ 0 := by
    intro z
    subst n
    exact (by decide : ¬ (2 : Nat)^4280 ≤ 0) large
  let k := n.log2 / 40
  have logLarge : 4280 ≤ n.log2 := (Nat.le_log2 nz).2 large
  have kLarge : 107 ≤ k := by dsimp [k]; omega
  have logLower : 40*k ≤ n.log2 := by dsimp [k]; omega
  have logUpper : n.log2 + 1 ≤ 40*k+40 := by dsimp [k]; omega
  have twoPos : 0 < (2 : Nat) := by decide
  have lower : 2^(40*k) ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_right twoPos logLower) (Nat.log2_self_le nz)
  have upper : n < 2^(40*k+40) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right twoPos logUpper)
  let h := 2^(21*k)
  have hle : h ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_right twoPos (show 21*k ≤ 40*k by omega)) lower
  have endpoint : n+h < 2^(40*k+41) := by
    rw [show 40*k+41 = (40*k+40)+1 by omega, Nat.pow_succ]
    omega
  have margin : (n+h)^13 < h^25 := by
    calc
      (n+h)^13 < (2^(40*k+41))^13 := Nat.pow_lt_pow_left endpoint (by decide)
      _ = 2^((40*k+41)*13) := (Nat.pow_mul _ _ _).symm
      _ ≤ 2^((21*k)*25) := Nat.pow_le_pow_right twoPos (by omega)
      _ = h^25 := Nat.pow_mul _ _ _
  obtain ⟨p, hp, pend, width⟩ := backward (n+h) (by omega)
  have past : n < p := by
    by_cases past : n < p
    · exact past
    · have bound := Nat.pow_le_pow_left (show h ≤ n+h-p by omega) 25
      omega
  refine ⟨p, hp, past, ?_⟩
  calc
    (p-n)^40 ≤ h^40 := Nat.pow_le_pow_left (by omega) 40
    _ = 2^((21*k)*40) := (Nat.pow_mul _ _ _).symm
    _ = 2^((40*k)*21) := congrArg (fun e : Nat => 2^e) (by omega)
    _ = (2^(40*k))^21 := Nat.pow_mul _ _ _
    _ ≤ n^21 := Nat.pow_le_pow_left lower 21

#print axioms forward_of_backward

end Erdos687.ShortIntervals
