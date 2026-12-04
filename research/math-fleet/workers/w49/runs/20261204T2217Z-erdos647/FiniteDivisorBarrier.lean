import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Multiples of a common modulus escape every divisor certificate drawn from
the modulus, even when each certified divisor is paired with its complement.
This identifies an obstruction to extending a finite modular sieve globally. -/

namespace W49.FiniteDivisorBarrier

/-- The proper divisors of a positive number all lie in its lower half. -/
theorem twice_card_divisors_le_budget (k : ℕ) : 2 * k.divisors.card ≤ k + 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have sub : k.properDivisors ⊆ Finset.Icc 1 (k / 2) := by
    intro x hx
    obtain ⟨j, hj, heq⟩ := (Nat.mem_properDivisors_iff_exists hk).mp hx
    have hle := Nat.mul_le_mul_left x (show 2 ≤ j by omega)
    have hpos := Nat.pos_of_mem_properDivisors hx
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · omega
  have hcard := Finset.card_le_card sub
  rw [Nat.card_Icc] at hcard
  rw [← Nat.cons_self_properDivisors hk, Finset.card_cons]
  omega

/-- At a multiple of Q, every divisor of both Q and the predecessor also
divides the shift. Even two copies of its divisor set fit the budget. -/
theorem common_modulus_escapes {n Q k d : ℕ} (hn : Q ∣ n) (hk : k ≤ n)
    (hd : d ∣ Q) (hp : d ∣ n - k) (hpos : 0 < k) :
    2 * d.divisors.card ≤ k + 2 := by
  have hsub := Nat.dvd_sub (dvd_trans hd hn) hp
  have heq : n - (n - k) = k := by omega
  rw [heq] at hsub
  have hcount := Finset.card_le_card (Nat.divisors_subset_of_dvd hpos.ne' hsub)
  have hbudget := twice_card_divisors_le_budget k
  omega

/-- Arbitrarily large multiples of the required wheel survive every such
test drawn from divisors bounded by D, at all positive offsets simultaneously. -/
theorem escapes_every_bounded_catalogue (D W B : ℕ) (hW : 0 < W) :
    ∃ n > B, W ∣ n ∧ ∀ k, 0 < k → k ≤ n → ∀ d, 0 < d → d ≤ D → d ∣ n-k →
      2 * d.divisors.card ≤ k+2 := by
  let Q := W * D.factorial
  have hQ : 0 < Q := Nat.mul_pos hW (Nat.factorial_pos D)
  let n := Q * (B + 1)
  have hn : Q ∣ n := ⟨B+1, rfl⟩
  have hlarge : B < n := by
    have hle := Nat.mul_le_mul_right (B+1) (show 1 ≤ Q by omega)
    simp only [Nat.one_mul] at hle
    change B < Q * (B+1)
    omega
  have hwq : W ∣ Q := dvd_mul_right W _
  refine ⟨n, hlarge, dvd_trans hwq hn, ?_⟩
  intro k hk hkn d hd hD hdiv
  have hdq : d ∣ Q := dvd_trans (Nat.dvd_factorial hd hD) (dvd_mul_left _ _)
  exact common_modulus_escapes hn hkn hdq hdiv hk

/-- Even the union of all certified small divisors, together with one
complement per divisor, cannot exceed the budget at a factorial multiple. -/
theorem combined_small_divisors_fit {D n k : ℕ} (hn : D.factorial ∣ n)
    (hk : 0 < k) (hkn : k ≤ n) :
    2 * ((n-k).divisors.filter (· ≤ D)).card ≤ k+2 := by
  have sub : (n-k).divisors.filter (· ≤ D) ⊆ k.divisors := by
    intro d hd
    obtain ⟨hmem, hD⟩ := Finset.mem_filter.mp hd
    have hfac := Nat.dvd_factorial (Nat.pos_of_mem_divisors hmem) hD
    have hsub := Nat.dvd_sub (dvd_trans hfac hn) (Nat.dvd_of_mem_divisors hmem)
    have heq : n - (n-k) = k := by omega
    rw [heq] at hsub
    exact Nat.mem_divisors.mpr ⟨hsub, hk.ne'⟩
  have hcard := Finset.card_le_card sub
  have hbudget := twice_card_divisors_le_budget k
  omega

#print axioms W49.FiniteDivisorBarrier.twice_card_divisors_le_budget
#print axioms W49.FiniteDivisorBarrier.common_modulus_escapes
#print axioms W49.FiniteDivisorBarrier.escapes_every_bounded_catalogue
#print axioms W49.FiniteDivisorBarrier.combined_small_divisors_fit

end W49.FiniteDivisorBarrier
