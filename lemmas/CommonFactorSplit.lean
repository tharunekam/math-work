import CompositeSuccessor

/-! A forced ordinary successor of the common level-24 Fermat factor
would supply a second copy of 3 if that factor were prime. -/

namespace CommonFactorSplit

open ModThreeElementary (IsPrime)
open CompositeSuccessor (OrdinaryComponents)

/-- Balanced evaluation keeps the checker stack logarithmic in the interval. -/
private def block (p : Nat) : Nat → Nat → Bool
  | 0, i => p % i != 0
  | k+1, i => block p k i && block p k (i+2^k)

private theorem join_blocks {p k i : Nat} (left : block p k i = true)
    (right : block p k (i+2^k) = true) : block p (k+1) i = true := by
  simp only [block, left, right, Bool.true_and]

private theorem no_divisor {p d : Nat} (k i : Nat) (lo : i ≤ d)
    (hi : d < i+2^k) (test : block p k i = true) : ¬ d ∣ p := by
  induction k generalizing i with
  | zero =>
    have eq : d = i := by change d < i+1 at hi; omega
    subst d
    intro divides
    simp [block, Nat.mod_eq_zero_of_dvd divides] at test
  | succ k ih =>
    change (block p k i && block p k (i+2^k)) = true at test
    have tests := Bool.and_eq_true_iff.mp test
    rw [Nat.pow_succ] at hi
    by_cases h : d < i+2^k
    · exact ih i lo h tests.1
    · exact ih (i+2^k) (by omega) (by omega) tests.2

private theorem prime_of_exclude {p b : Nat} (hp : 2 ≤ p) (hb : p < b*b)
    (exclude : ∀ d : Nat, 2 ≤ d → d < b → ¬d ∣ p) : IsPrime p := by
  refine ⟨hp, ?_⟩
  intro a c fac
  by_cases a1 : a = 1
  · exact Or.inl a1
  by_cases c1 : c = 1
  · exact Or.inr c1
  have ha : a ≠ 0 := by intro h; simp [h] at fac; omega
  have hc : c ≠ 0 := by intro h; simp [h] at fac; omega
  by_cases small : a < b
  · exact False.elim (exclude a (by omega) small ⟨c, fac⟩)
  · have sc : c < b := by
      by_cases h : b ≤ c
      · have bound := Nat.mul_le_mul (show b ≤ a by omega) h
        omega
      · omega
    exact False.elim (exclude c (by omega) sc ⟨a, fac.trans (Nat.mul_comm a c)⟩)

private abbrev q : Nat := 22083602683

-- Each 2,048-divisor block is independently checked by kernel reduction.
set_option maxHeartbeats 0 in
private theorem trial_first : block q 17 2 = true := by
  iterate 6 (all_goals apply join_blocks)
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 0 in
private theorem trial_second : block q 14 131074 = true := by
  iterate 3 (all_goals apply join_blocks)
  all_goals as_aux_lemma => decide +kernel

private theorem prime_seed : IsPrime q := by
  apply prime_of_exclude (b := 148606) (by decide) (by decide)
  intro d lo hi
  by_cases first : d < 131074
  · exact no_divisor 17 2 lo first trial_first
  by_cases second : d < 147458
  · exact no_divisor 14 131074 (by omega) second trial_second
  exact no_divisor 11 147458 (by omega) (by change d < 149506; omega) (by decide +kernel)

private theorem prime17 : IsPrime 17 :=
  prime_of_exclude (b := 5) (by decide) (by decide)
    (fun d lo hi => no_divisor 2 2 lo (by change d < 6; omega) (by decide))

private theorem cancel_two {p n : Nat} (cop : Nat.gcd p 2 = 1) (h : p ∣ 2*n) : p ∣ n := by
  have h' := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  simpa only [cop, Nat.one_mul] using h'

private theorem residue_facts (x : Nat) (hx : x % 44167205366 = 44167205363) :
    53 < (x+1)/2 ∧ q ∣ (x+1)/2+1 := by
  have heq := Nat.mod_add_div x 44167205366
  rw [hx] at heq
  refine ⟨by omega, ⟨x/44167205366 + 1, ?_⟩⟩
  unfold q
  omega

/-- A witness in the certified residue class forces an ordinary successor leading to 9 ∣ n. -/
theorem not_prime_of_residue {x n : Nat} (hx : x % 44167205366 = 44167205363)
    (ordinary : OrdinaryComponents n) (three_simple : ¬9 ∣ n)
    (dividesF : (x+1)/2 ∣ n) : ¬ IsPrime ((x+1)/2) := by
  intro primeF
  obtain ⟨large, seed⟩ := residue_facts x hx
  have comp := ordinary _ primeF (by omega) (by omega) dividesF
  have dq := cancel_two (by decide : Nat.gcd q 2 = 1) (Nat.dvd_trans seed comp)
  have cq := ordinary q prime_seed (by decide) (by decide) dq
  have d17 := cancel_two (by decide : Nat.gcd 17 2 = 1)
    (Nat.dvd_trans (by decide : 17 ∣ q+1) cq)
  have c17 := ordinary 17 prime17 (by decide) (by decide) d17
  exact three_simple (cancel_two (by decide : Nat.gcd 9 2 = 1)
    (Nat.dvd_trans (by decide : 9 ∣ 17+1) c17))

/-- The common generalized Fermat factor must split when 53 is the unique
repeated odd prime in a unitary perfect number at binary level 24. -/
theorem common_factor_not_prime {n : Nat} (ordinary : OrdinaryComponents n)
    (three_simple : ¬9 ∣ n) (dividesF : (53^(2^24)+1)/2 ∣ n) :
    ¬ IsPrime ((53^(2^24)+1)/2) := by
  apply not_prime_of_residue _ ordinary three_simple dividesF
  exact (Level24SeedArithmetic.squareResidue_eq 53 44167205366 24).symm.trans (by decide)

end CommonFactorSplit
