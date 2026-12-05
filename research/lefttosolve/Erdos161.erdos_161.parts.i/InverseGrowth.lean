import Mathlib

/-! Quadratic exponential bounds for Ramsey numbers correspond to square-root logarithmic lower bounds for their inverse. -/

namespace Erdos161InverseGrowth

/-- For the first forcing size `R k`, the endpoint threshold satisfies
`F n ≤ k` exactly below that size. A monotone upper envelope for `R` is
equivalent to a pointwise lower bound for its inverse threshold. -/
theorem envelope_iff {F R : ℕ → ℕ}
    (cross : ∀ n k, F n ≤ k ↔ n < R k) {g : ℕ → ℕ} (hg : Monotone g) :
    (∀ k, R k ≤ g k) ↔ ∀ n, n < g (F n) := by
  constructor
  · intro h n
    exact ((cross n (F n)).mp le_rfl).trans_le (h (F n))
  · intro h k
    by_contra! hk
    have small : F (g k) ≤ k := (cross (g k) k).mpr hk
    exact (not_lt_of_ge (hg small)) (h (g k))

/-- An explicit quadratic-exponential Ramsey envelope is equivalent to a
square-root lower bound on the endpoint threshold. The added 1 accommodates
small clique orders. Positive sizes avoid the convention for the log of 0. -/
theorem quadratic_envelope_iff_sqrt_log {F R : ℕ → ℕ}
    (cross : ∀ n k, F n ≤ k ↔ n < R k) (C : ℕ) :
    (∀ k, R k ≤ 2 ^ (C * (k + 1)) ^ 2) ↔
      ∀ n, 0 < n → Nat.sqrt (Nat.log 2 n) < C * (F n + 1) := by
  let g (k : ℕ) := 2 ^ (C * (k + 1)) ^ 2
  have hg : Monotone g := by
    intro a b hab
    dsimp [g]
    gcongr <;> norm_num
  change (∀ k, R k ≤ g k) ↔ _
  rw [envelope_iff cross hg]
  constructor
  · intro h n hn
    apply Nat.sqrt_lt'.mpr
    exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn.ne').mpr (h n)
  · intro h n
    by_cases hn : n = 0
    · subst n
      dsimp [g]
      positivity
    · exact Nat.lt_pow_of_log_lt (by decide : 1 < 2)
        (Nat.sqrt_lt'.mp (h n (Nat.pos_of_ne_zero hn)))

/-- The crossing law itself forces monotonicity of the Ramsey number. -/
theorem ramsey_monotone {F R : ℕ → ℕ}
    (cross : ∀ n k, F n ≤ k ↔ n < R k) : Monotone R := by
  intro a b hab
  by_contra! h
  have small := (cross (R b) a).mpr h
  exact (Nat.lt_irrefl _) ((cross (R b) b).mp (small.trans hab))

/-- A bound for all sufficiently large clique orders gives the same inverse
growth criterion. Monotonicity controls the finite prefix of `R`. -/
theorem eventual_envelope_iff_sqrt_log {F R : ℕ → ℕ}
    (cross : ∀ n k, F n ≤ k ↔ n < R k) :
    (∃ C K : ℕ, ∀ k ≥ K, R k ≤ 2 ^ (C * (k + 1)) ^ 2) ↔
      ∃ D : ℕ, ∀ n, 0 < n → Nat.sqrt (Nat.log 2 n) < D * (F n + 1) := by
  constructor
  · rintro ⟨C, K, h⟩
    let D := max C (R K + 1)
    refine ⟨D, (quadratic_envelope_iff_sqrt_log cross D).mp ?_⟩
    have hC : C ≤ D := le_max_left _ _
    intro k
    by_cases hk : K ≤ k
    · exact (h k hk).trans (by gcongr <;> norm_num)
    · have hsmall : R k ≤ R K := ramsey_monotone cross (by omega)
      have hRK : R K ≤ D := (Nat.le_succ _).trans (le_max_right _ _)
      have hprod : D ≤ D * (k + 1) := by
        calc
          D = D * 1 := (Nat.mul_one D).symm
          _ ≤ D * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      have hsquare : D * (k + 1) ≤ (D * (k + 1)) ^ 2 := by
        generalize D * (k + 1) = m
        cases m <;> simp [pow_two] <;> nlinarith
      calc
        R k ≤ R K := hsmall
        _ ≤ 2 ^ (R K) := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ 2 ^ (D * (k + 1)) ^ 2 := by
          have hexp := hRK.trans (hprod.trans hsquare)
          gcongr <;> norm_num
  · rintro ⟨D, h⟩
    exact ⟨D, 0, fun k _ => (quadratic_envelope_iff_sqrt_log cross D).mpr h k⟩

end Erdos161InverseGrowth

#print axioms Erdos161InverseGrowth.eventual_envelope_iff_sqrt_log
