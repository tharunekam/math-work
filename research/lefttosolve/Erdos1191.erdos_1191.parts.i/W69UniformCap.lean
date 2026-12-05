import W69Equivalence

/-! # Uniform dyadic caps for a possible counterexample -/

namespace W69UniformCap

/-- A counterexample can be sought with one integer coefficient and a cap at
every dyadic rank. The added one includes the first dyadic rank. -/
theorem root_iff_no_uniform_cap :
    (type_of% @Erdos1191.erdos_1191.parts.i) ↔
      ¬ ∃ a : ℕ → ℕ, StrictMono a ∧ IsSidon (Set.range a) ∧
        ∃ D : ℕ, ∀ k : ℕ, a (2 ^ k) ≤ D * (k + 1) * (2 ^ k) ^ 2 := by
  rw [W69Equivalence.root_iff_dyadic_rank_escape]
  constructor
  · rintro escape ⟨a, ha, hs, D, cap⟩
    obtain ⟨k, hk, he⟩ := escape a ha hs (2 * D + 1) 1 (by omega)
    have hcoef : D * (k + 1) ≤ (2 * D + 1) * k := by
      have hm := Nat.mul_le_mul_left D hk
      nlinarith
    exact (not_lt_of_ge ((cap k).trans (Nat.mul_le_mul_right _ hcoef))) he
  · intro noCap a ha hs d N hd
    by_contra! bounded
    let D := max d (a (2 ^ N))
    apply noCap
    refine ⟨a, ha, hs, D, fun k => ?_⟩
    by_cases hNk : N ≤ k
    · exact (bounded k hNk).trans (Nat.mul_le_mul_right _ <|
        Nat.mul_le_mul (le_max_left _ _) (Nat.le_succ k))
    · have hpow : (2 : ℕ) ^ k ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
      have hD : D ≤ D * (k + 1) * (2 ^ k) ^ 2 := by
        calc
          D = D * 1 * 1 := by simp
          _ ≤ D * (k + 1) * (2 ^ k) ^ 2 := Nat.mul_le_mul
            (Nat.mul_le_mul_left D (by omega))
            (Nat.succ_le_of_lt (by positivity : 0 < ((2 : ℕ) ^ k) ^ 2))
      exact (ha.monotone hpow).trans ((le_max_right _ _).trans hD)

end W69UniformCap
