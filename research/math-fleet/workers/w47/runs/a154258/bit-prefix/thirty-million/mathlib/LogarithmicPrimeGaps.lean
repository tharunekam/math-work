import PrimorialBlocks

namespace A154258.PrimorialBlocks

private theorem height_le_four_pow (k : ℕ) : k ≤ 4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 0 < 4^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

/-- One block for any independently chosen budget and length, including a bound
on the binary logarithm of every input in the block. -/
theorem controlled_block (H L : ℕ) :
    ∃ s : ℕ, H ≤ s ∧ ∀ j ≤ L,
      (s+j).log2 ≤ 2*(H+L+2)+1 ∧
      ∀ p u : ℕ, Nat.Prime p → s+j = p+u → H < u := by
  let K := H+L+2
  let P := primorial K
  refine ⟨P+H+2, by omega, ?_⟩
  intro j hj
  constructor
  · have hP : P ≤ 4^K := primorial_le_four_pow _
    have hK := height_le_four_pow K
    have hsize : P+H+2+j ≤ 4^K * 2 := by dsimp [K] at hK hP ⊢; omega
    have e : 2^(2*K+1) = 4^K*2 := by
      rw [pow_succ, pow_mul, show (2:ℕ)^2=4 by decide]
    have bound : P+H+2+j ≤ 2^(2*K+1) := e.symm ▸ hsize
    have positive : 0 < 2^(2*K+1) := Nat.pow_pos (by decide)
    have strict : P+H+2+j < 2^(2*K+1+1) := by rw [Nat.pow_succ]; omega
    have lg := (Nat.log2_lt (show P+H+2+j ≠ 0 by omega)).mpr strict
    change (P+H+2+j).log2 ≤ 2*K+1
    omega
  · intro p u hp heq
    by_contra! hu
    have bad := periodic_exclusion H L 1 (by decide) j hj u hu
    change ¬ Nat.Prime (1*P+H+2+j-u) at bad
    rw [Nat.one_mul, show P+H+2+j-u = p by omega] at bad
    exact bad hp

/-- On a block of any prescribed finite length starting beyond any given
threshold, every residual prime requires a shift at least
D/(2D+1) times the integer binary logarithm of the input. -/
theorem prime_shift_logarithmic_blocks (D L N : ℕ) :
    ∃ s : ℕ, N ≤ s ∧ ∀ j ≤ L, ∀ p u : ℕ,
      Nat.Prime p → s+j = p+u → D*(s+j).log2 ≤ (2*D+1)*u := by
  let H := N + D*(2*L+3)
  obtain ⟨s, hs, hb⟩ := controlled_block H L
  refine ⟨s, by dsimp [H] at hs; omega, ?_⟩
  intro j hj p u hp heq
  obtain ⟨hlog, hshift⟩ := hb j hj
  have hlarge := hshift p u hp heq
  have residue : D*(2*L+3) ≤ u := by dsimp [H] at hlarge; omega
  calc
    D*(s+j).log2 ≤ D*(2*u+(2*L+3)) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*D)*u + D*(2*L+3) := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm D 2]
    _ ≤ (2*D)*u + u := Nat.add_le_add_left residue _
    _ = (2*D+1)*u := by rw [Nat.add_mul, Nat.one_mul]

/-- Specialization to the prime and Fibonacci indices of the original problem. -/
theorem fibonacci_shift_logarithmic_blocks (D L N : ℕ) :
    ∃ s : ℕ, N ≤ s ∧ ∀ j ≤ L, ∀ p i t : ℕ,
      Nat.Prime p → s+j = p + Nat.fib i + (Nat.fib t)^2 →
        D*(s+j).log2 ≤ (2*D+1)*(Nat.fib i+(Nat.fib t)^2) := by
  obtain ⟨s, hs, hb⟩ := prime_shift_logarithmic_blocks D L N
  refine ⟨s, hs, ?_⟩
  intro j hj p i t hp h
  exact hb j hj p _ hp (by simpa only [Nat.add_assoc] using h)

#print axioms controlled_block
#print axioms prime_shift_logarithmic_blocks
#print axioms fibonacci_shift_logarithmic_blocks

end A154258.PrimorialBlocks
