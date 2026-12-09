import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Fib.Basic

namespace A154258.PrimorialBlocks

/-- Every shift through H leaves a composite residual throughout a block of L+1 inputs.
The indicated blocks recur with the squarefree period given by a primorial. -/
theorem periodic_exclusion (H L a : ℕ) (ha : 0 < a) (j : ℕ) (hj : j ≤ L)
    (u : ℕ) (hu : u ≤ H) :
    ¬ Nat.Prime (a * primorial (H+L+2) + H+2+j-u) := by
  let d := H+2+j-u
  have hd : 2 ≤ d := by dsimp [d]; omega
  have upper : d ≤ H+L+2 := by dsimp [d]; omega
  have hp : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
  have hpd : d.minFac ≤ d := Nat.minFac_le (by omega)
  have hm : d.minFac ∣ primorial (H+L+2) := hp.dvd_primorial_iff.mpr (le_trans hpd upper)
  have hm' : d.minFac ∣ a * primorial (H+L+2) :=
    Nat.dvd_trans hm (Nat.dvd_mul_left _ _)
  have hpos := Nat.mul_pos ha (primorial_pos (H+L+2))
  have htwo := hp.two_le
  have eqn : a * primorial (H+L+2) + H+2+j-u = a * primorial (H+L+2) + d := by
    dsimp [d]
    omega
  rw [eqn]
  intro prime
  have bad := prime.eq_one_or_self_of_dvd d.minFac (Nat.dvd_add hm' (Nat.minFac_dvd d))
  omega

/-- After any N, a block excluding all shifts through H starts within this explicit distance. -/
theorem bounded_wait (H L N : ℕ) :
    ∃ s : ℕ, N ≤ s ∧ s ≤ N + 4^(H+L+2) + H+2 ∧
      ∀ j ≤ L, ∀ u ≤ H, ¬ Nat.Prime (s+j-u) := by
  let P := primorial (H+L+2)
  let a := N/P + 1
  have hp : 0 < P := primorial_pos _
  have ha : 0 < a := Nat.zero_lt_succ (N/P)
  have decomposition := Nat.mod_add_div N P
  have remlt := Nat.mod_lt N hp
  have periodBound : P ≤ 4^(H+L+2) := primorial_le_four_pow _
  have e : a * P = P * (N/P) + P := by
    dsimp [a]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N/P) P]
  refine ⟨a*P+H+2, by omega, by omega, ?_⟩
  intro j hj u hu
  exact periodic_exclusion H L a ha j hj u hu

private theorem le_four_pow (k : ℕ) : k ≤ 4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 0 < 4^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

/-- An arbitrarily distant block of K+1 consecutive inputs has the following property.
Every Fibonacci shift in a prime representation exceeds K, although all inputs
in the block are at most 2^(4*K+5). The prime may have either parity. -/
theorem logarithmic_blocks (K : ℕ) :
    ∃ s : ℕ, K ≤ s ∧ ∀ j ≤ K, s+j ≤ 2^(4*K+5) ∧
      ∀ p i t : ℕ, Nat.Prime p → s+j = p + Nat.fib i + (Nat.fib t)^2 →
        K < Nat.fib i + (Nat.fib t)^2 := by
  let P := primorial (K+K+2)
  refine ⟨P+K+2, by omega, ?_⟩
  intro j hj
  constructor
  · have hP : P ≤ 4^(K+K+2) := primorial_le_four_pow _
    have hK := le_four_pow (K+K+2)
    have hpow : 2^(4*K+5) = 4^(K+K+2)*2 := by
      rw [show 4*K+5 = 2*(K+K+2)+1 by omega, pow_succ, pow_mul, show (2:ℕ)^2=4 by decide]
    rw [hpow]
    omega
  · intro p i t hp hsum
    by_contra! h
    have noPrime := periodic_exclusion K K 1 (by decide) j hj
      (Nat.fib i + (Nat.fib t)^2) h
    change ¬ Nat.Prime (1*P+K+2+j-(Nat.fib i+(Nat.fib t)^2)) at noPrime
    rw [Nat.one_mul, show P+K+2+j-(Nat.fib i+(Nat.fib t)^2) = p by omega] at noPrime
    exact noPrime hp

#print axioms periodic_exclusion
#print axioms bounded_wait
#print axioms logarithmic_blocks

end A154258.PrimorialBlocks
