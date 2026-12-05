import Mathlib.Tactic.Ring

namespace A154258.Gaps

/-- A return to the initial Fibonacci state preserves all forward values. -/
theorem fibonacci_forward_return {R : Type*} [CommRing R] (f : ℕ → R)
    (f0 : f 0 = 0) (f1 : f 1 = 1)
    (step : ∀ n, f (n+2) = f (n+1) + f n) {M : ℕ}
    (h0 : f M = 0) (h1 : f (M+1) = 1) (t : ℕ) : f (M+t) = f t := by
  have pair : ∀ i, f (M+i) = f i ∧ f (M+i+1) = f (i+1) := by
    intro i
    induction i with
    | zero => exact ⟨h0.trans f0.symm, h1.trans f1.symm⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      change f (M+i+2) = f (i+2)
      rw [step (M+i), step i, ih.1, ih.2]
  exact (pair t).1

/-- Reflection about a return time preserves each squared Fibonacci value in
every commutative ring, including the residue rings for the covering primes. -/
theorem fibonacci_reflected_square {R : Type*} [CommRing R] (f : ℕ → R)
    (f0 : f 0 = 0) (f1 : f 1 = 1)
    (step : ∀ n, f (n+2) = f (n+1) + f n) {M : ℕ}
    (h0 : f M = 0) (h1 : f (M+1) = 1) (t : ℕ) (ht : t ≤ M) :
    f (M-t) ^ 2 = f t ^ 2 := by
  have pair : ∀ i ≤ M,
      f (M-i) = -((-1:R)^i)*f i ∧
      f (M+1-i) = (-1:R)^i*(f (i+1)-f i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [h0, h1, f0, f1]
    | succ i ih =>
      intro hi
      obtain ⟨u,v⟩ := ih (by omega)
      have one : M-(i+1)+1 = M-i := by omega
      have two : M-(i+1)+2 = M+1-i := by omega
      have rel := step (M-(i+1))
      rw [one,two] at rel
      constructor
      · have back : f (M-(i+1)) = f (M+1-i)-f (M-i) := by rw [rel]; ring
        rw [back, v, u, pow_succ]
        ring
      · rw [show M+1-(i+1) = M-i by omega, u, pow_succ, step i]
        ring
  have sign : ∀ i, ((-1:R)^i)^2 = 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        rw [pow_succ (-1 : R) i, mul_pow, ih]
        norm_num
  rw [(pair t ht).1, mul_pow, neg_sq, sign, one_mul]

end A154258.Gaps

#print axioms A154258.Gaps.fibonacci_forward_return
#print axioms A154258.Gaps.fibonacci_reflected_square
