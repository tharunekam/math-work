import MO512339PrimeCyclicProof

/-!
Research candidate for Jonathan Love's prime-modulus follow-up on MathOverflow 512339.
See the accompanying verification record for the checked artifact and its scope.
The import names the unchanged archived proof module from the standalone verification run.
-/

open scoped BigOperators

namespace PrimeCyclicCandidate

noncomputable section

def moment {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (∑ j, u j) * (∑ j, (u j) ^ 3) - (∑ j, (u j) ^ 2) ^ 2

/-- Because `i ≤ n` and `2*n+1 < N`, adding one period before subtracting
represents `k-i` modulo `N` even when `k < i`. -/
def cyclic {n N : ℕ} (hSize : 2 * n + 1 < N)
    (x : Fin (n + 1) → ℝ) (y : Fin N → ℝ) (k : Fin N) : ℝ :=
  ∑ i : Fin (n + 1),
    x i * y ⟨(k.val + N - i.val) % N, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) hSize)⟩

/-- For each degree there is a positive constant for every admissible prime modulus
and all pairs of nonnegative real coefficient vectors. -/
def lowerBound : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, Nat.Prime N → ∀ hSize : 2 * n + 1 < N,
      ∀ (x : Fin (n + 1) → ℝ) (y : Fin N → ℝ),
        (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) →
          C * moment x * moment y ≤ moment (cyclic (n := n) hSize x y)

example {m : ℕ} (u : Fin m → ℝ) :
    moment u = _root_.PrimeCyclic.F u := rfl

example (hSize : 2 * (2 : ℕ) + 1 < 7) (x : Fin 3 → ℝ) (y : Fin 7 → ℝ) :
    cyclic (n := 2) (N := 7) hSize x y = _root_.PrimeCyclic.cyclicConvolution x y := rfl

theorem noLowerBound : ¬ lowerBound := by
  intro h
  obtain ⟨C, hC, bound⟩ := h 2
  obtain ⟨hPrime, hSize, x, y, hx, hy, _, _, _, fails⟩ :=
    _root_.PrimeCyclic.prime_cyclic_counterexample
  exact (fails C hC) (bound 7 hPrime hSize x y
    (fun i => le_of_lt (hx i)) (fun j => le_of_lt (hy j)))

end

end PrimeCyclicCandidate
