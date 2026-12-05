import AdmissibleIncrement

/-!
# A large Jacobsthal increment inside every sufficiently long block of new primes

A block of m increasing primes gains at least the least admissible (m+1)-tuple
diameter. If this exceeds m times B, some individual jump in every such block exceeds B.
-/

namespace WheelAdmissible

theorem block_increment (p : ℕ → ℕ) (inc : StrictMono p) (prime : ∀ i, (p i).Prime)
    (n m : ℕ) (enough : m + 1 ≤ p n) :
    Erdos687.Y (p n) + minDiameter (m+1) ≤ Erdos687.Y (p (n+m)) := by
  classical
  let f (i : ℕ) := p (n+i+1)
  have inj : Function.Injective f := by
    intro i j eq
    have same := inc.injective eq
    omega
  let P := (Finset.range m).image f
  have card : P.card = m := by
    simp only [P,Finset.card_image_of_injective _ inj,Finset.card_range]
  have fresh : ∀ q ∈ P, p n < q ∧ q ≤ p (n+m) ∧ q.Prime := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have im := Finset.mem_range.mp hi
    exact ⟨inc (by omega : n < n+i+1),inc.monotone (by omega : n+i+1 ≤ n+m),prime _⟩
  have total := canonical_increment (inc.monotone (Nat.le_add_right n m))
    (show P.card + 1 ≤ p n by omega) fresh
  simpa only [card] using total

theorem exists_large_increment (p : ℕ → ℕ) (inc : StrictMono p) (prime : ∀ i, (p i).Prime)
    (n m B : ℕ) (enough : m+1 ≤ p n) (large : B*m < minDiameter (m+1)) :
    ∃ i < m, Erdos687.Y (p (n+i)) + B < Erdos687.Y (p (n+i+1)) := by
  have total := block_increment p inc prime n m enough
  by_contra! small
  have upper (j : ℕ) (jm : j ≤ m) :
      Erdos687.Y (p (n+j)) ≤ Erdos687.Y (p n) + B*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have previous := ih (by omega)
      have single := small j (by omega)
      rw [Nat.mul_succ]
      exact single.trans (by omega)
  have cap := upper m le_rfl
  omega

#print axioms block_increment
#print axioms exists_large_increment

end WheelAdmissible
