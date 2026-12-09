import ResidualSharpBound
import ResidualFactorSearch6070

/-! Effective search for the binary exponent in a bounded residual Euler balance.
The fixed-parameter bounds are due to session sess-20261208-2233-2b25. -/

namespace ResidualEffectiveBound

/-- Largest exponent worth inspecting for the residual Euler equation at this support bound. -/
def residualMaxExponent (slots N : Nat) : Nat :=
  (2 * envelope slots slots N - 1).log2

theorem exponent_le_residualMax {slots D N a : Nat} {ps : List Nat} (hD : 0 < D)
    (hlen : ps.length ≤ slots)
    (bal : D * (2^a + 1) * numerator ps = N * 2^a * denominator ps) :
    a ≤ residualMaxExponent slots N := by
  have h := sharp_parameter_bound slots slots N D N (2^a) ps hD hlen
    (Nat.le_refl _) (Nat.le_refl _) bal
  have hpos : 0 < (2:Nat)^a := Nat.pow_pos (by decide)
  apply (Nat.le_log2 (by omega : 2 * envelope slots slots N - 1 ≠ 0)).2
  omega

/-- Clearing the exact dyadic power in the registered residual balance preserves
the equation in both directions, including the endpoint k₀ = a + 1. -/
theorem residual_dyadic_balance_iff {a k₀ N : Nat} {ps : List Nat}
    (hk : 1 ≤ k₀) (ha : k₀ ≤ a+1) :
    (2^a + 1) * numerator ps = 2^(a+1-k₀) * N * denominator ps ↔
    2^(k₀-1) * (2^a + 1) * numerator ps = N * 2^a * denominator ps := by
  have ex : (k₀-1)+(a+1-k₀) = a := by omega
  have rhs : 2^(k₀-1) * (2^(a+1-k₀) * N * denominator ps) =
      N * 2^a * denominator ps := by
    calc
      _ = N * (2^(k₀-1) * 2^(a+1-k₀)) * denominator ps := by ac_rfl
      _ = _ := by rw [← Nat.pow_add, ex]
  have lhs := Nat.mul_assoc (2^(k₀-1)) (2^a+1) (numerator ps)
  constructor
  · intro eqn
    rw [lhs, eqn, rhs]
  · intro eqn
    apply Nat.eq_of_mul_eq_mul_left (n := 2^(k₀-1)) (Nat.pow_pos (by decide : 0 < 2))
    rw [← lhs, rhs]
    exact eqn


/-- Enumerate exponent/list pairs for the registered stripped balance.
Only exponents at least `k₀-1` and at most the certified logarithmic cutoff are visited. -/
def dyadicFactorSearch (accept : Nat → Bool) (spacing slots N k₀ lower : Nat) :
    List (Nat × List Nat) :=
  let D := 2^(k₀-1)
  (List.range (residualMaxExponent slots N + 1)).flatMap fun a =>
    if k₀ ≤ a+1 then
      (factorSearch accept spacing slots (D*(2^a+1)) (N*2^a) lower).map
        (fun ps => (a, ps))
    else []

/-- Soundness and completeness against the original dyadic balance, without
a search cutoff in the specification. The filter may express restrictions on primes. -/
theorem mem_dyadicFactorSearch_iff (accept : Nat → Bool) (spacing slots N k₀ lower a : Nat)
    (ps : List Nat) (hk : 1 ≤ k₀) :
    (a,ps) ∈ dyadicFactorSearch accept spacing slots N k₀ lower ↔
    k₀ ≤ a+1 ∧ ps.length ≤ slots ∧ (∀ p ∈ ps, lower ≤ p ∧ accept p = true) ∧
      ps.Pairwise (fun p q => p+spacing ≤ q) ∧
      (2^a+1)*numerator ps = 2^(a+1-k₀)*N*denominator ps := by
  have posD : 0 < (2:Nat)^(k₀-1) := Nat.pow_pos (by decide)
  constructor
  · intro hm
    obtain ⟨b, _, hmem⟩ := List.mem_flatMap.mp hm
    by_cases hb : k₀ ≤ b+1
    · simp only [if_pos hb, List.mem_map] at hmem
      obtain ⟨xs, hx, he⟩ := hmem
      cases he
      have hG := Nat.mul_pos posD (Nat.zero_lt_succ (2^a))
      obtain ⟨length, lower', order, balance⟩ :=
        (mem_factorSearch_iff _ _ _ _ _ _ _ hG).mp hx
      exact ⟨hb, length, lower', order, (residual_dyadic_balance_iff hk hb).mpr balance⟩
    · simp [hb] at hmem
  · rintro ⟨ha, length, lower', order, balance⟩
    have cleared := (residual_dyadic_balance_iff hk ha).mp balance
    have limit := exponent_le_residualMax posD length cleared
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    simp only [if_pos ha, List.mem_map]
    refine ⟨ps, ?_, rfl⟩
    exact (mem_factorSearch_iff _ _ _ _ _ _ _ (Nat.mul_pos posD (Nat.zero_lt_succ _))).mpr
      ⟨length, lower', order, cleared⟩

end ResidualEffectiveBound
