import Level24PrimeHalves

/-! A prime half-chain in a set closed under ordinary prime successors.
The modulus-eleven obstruction applies to any prime seed above five. -/

namespace PrimeHalfDescent

open Level24PrimeHalves (halfIter)
open ModThreeElementary (IsPrime)

private theorem odd_prime {p : Nat} (prime : IsPrime p) (gt : 5 < p) : p % 2 = 1 := by
  apply Classical.byContradiction
  intro bad
  have eqn : p = 2 * (p / 2) := by omega
  rcases prime.2 2 (p / 2) eqn with h | h <;> omega

private theorem ordinary_next {p : Nat} (prime : IsPrime p) (gt : 5 < p)
    (next : IsPrime ((p + 1) / 2)) : 5 < (p + 1) / 2 ∧ (p + 1) / 2 ≠ 53 := by
  have odd := odd_prime prime gt
  constructor
  · apply Classical.byContradiction
    intro bad
    have cases : p = 7 ∨ p = 9 := by omega
    rcases cases with h | h
    · subst p
      rcases next.2 2 2 (by decide) with h | h <;> omega
    · subst p
      rcases prime.2 3 3 (by decide) with h | h <;> omega
  · intro h
    have eqn : p = 105 := by omega
    subst p
    rcases prime.2 3 35 (by decide) with bad | bad <;> omega

theorem halfIter_succ (k p : Nat) : halfIter (k+1) p = (halfIter k p + 1) / 2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih ((p+1)/2)

private theorem prefix_state {n p : Nat} (start : p ∣ n) (gt : 5 < p) (ordinary : p ≠ 53)
    (close : ∀ q : Nat, IsPrime q → 5 < q → q ≠ 53 → q ∣ n → (q+1)/2 ∣ n)
    (k : Nat) (earlierPrime : ∀ i : Nat, i < k → IsPrime (halfIter i p)) :
    halfIter k p ∣ n ∧ 1 < halfIter k p ∧
    (IsPrime (halfIter k p) → 5 < halfIter k p ∧ halfIter k p ≠ 53) ∧
    2^k * halfIter k p + 1 = p + 2^k := by
  induction k with
  | zero =>
    exact ⟨start, by change 1 < p; omega, fun _ => ⟨gt, ordinary⟩, by simp [halfIter]⟩
  | succ k ih =>
    obtain ⟨dvd, _, ord, eqn⟩ := ih (fun i hi => earlierPrime i (by omega))
    have prime := earlierPrime k (by omega)
    obtain ⟨large, simple⟩ := ord prime
    have odd := odd_prime prime large
    have double : 2 * ((halfIter k p + 1) / 2) = halfIter k p + 1 := by omega
    rw [halfIter_succ]
    refine ⟨close _ prime large simple dvd, by omega, ordinary_next prime large, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, double, Nat.mul_add, Nat.mul_one]
    omega

private theorem strike_table : ∀ r : Fin 11, r.val ≠ 1 → ∃ j : Fin 10,
    ∀ z : Fin 11, (2^j.val * z.val + 1) % 11 = (r.val + 2^j.val) % 11 → z.val = 0 := by
  decide

private theorem mod_step (u v m : Nat) :
    (u * (v % m) + 1) % m = (u * v + 1) % m := by
  rw [Nat.add_mod (u * (v % m)) 1 m, Nat.add_mod (u * v) 1 m,
      Nat.mul_mod u (v % m) m, Nat.mul_mod u v m, Nat.mod_mod]

/-- A residue hit within one step beyond the proposed bound forces a
genuine first composite divisor before that hit. -/
theorem first_composite_of_strike {n p m limit : Nat} (start : p ∣ n) (prime : IsPrime p)
    (gt : 5 < p) (ordinary : p ≠ 53) (hm : 0 < m) (absent : ¬ m ∣ n)
    (close : ∀ q : Nat, IsPrime q → 5 < q → q ≠ 53 → q ∣ n → (q+1)/2 ∣ n)
    (hit : ∃ j : Nat, j ≤ limit + 1 ∧ ∀ z : Fin m,
      (2^j * z.val + 1) % m = (p % m + 2^j) % m → z.val = 0) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ limit ∧ (∀ i : Nat, i < k → IsPrime (halfIter i p)) ∧
      halfIter k p ∣ n ∧ 1 < halfIter k p ∧ ¬ IsPrime (halfIter k p) := by
  have fails : ∃ i : Nat, i ≤ limit ∧ ¬ IsPrime (halfIter i p) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨j, bound, strike⟩ := hit
    have earlierPrime : ∀ i : Nat, i < j → IsPrime (halfIter i p) := by
      intro i hi
      apply Classical.byContradiction
      intro bad
      exact no ⟨i, by omega, bad⟩
    obtain ⟨dvd, _, _, eqn⟩ := prefix_state start gt ordinary close j earlierPrime
    let z : Fin m := ⟨halfIter j p % m, Nat.mod_lt _ hm⟩
    have zero := strike z (by
      change (2^j * (halfIter j p % m) + 1) % m = (p % m + 2^j) % m
      rw [mod_step, eqn, Nat.mod_add_mod])
    exact absent (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero zero) dvd)
  have choose : ∀ m : Nat, (∃ i : Nat, i ≤ m ∧ ¬ IsPrime (halfIter i p)) →
      ∃ k : Nat, k ≤ m ∧ ¬ IsPrime (halfIter k p) ∧ (∀ i : Nat, i < k → IsPrime (halfIter i p)) := by
    intro m
    induction m with
    | zero =>
      rintro ⟨i, hi, bad⟩
      exact ⟨i, hi, bad, fun j hj => by omega⟩
    | succ m ih =>
      intro witness
      by_cases earlier : ∃ i : Nat, i ≤ m ∧ ¬ IsPrime (halfIter i p)
      · obtain ⟨k, hk, bad, earlierPrime⟩ := ih earlier
        exact ⟨k, by omega, bad, earlierPrime⟩
      · obtain ⟨k, hk, bad⟩ := witness
        refine ⟨k, hk, bad, ?_⟩
        intro i hi
        apply Classical.byContradiction
        intro h
        exact earlier ⟨i, by omega, h⟩
  obtain ⟨k, hk, bad, earlierPrime⟩ := choose limit fails
  obtain ⟨dvd, large, _, _⟩ := prefix_state start gt ordinary close k earlierPrime
  have pos : k ≠ 0 := by intro h; subst k; exact bad prime
  exact ⟨k, by omega, hk, earlierPrime, dvd, large, bad⟩

/-- The first composite half is a divisor of n. Reaching it takes at most eight steps. -/
theorem first_composite {n p : Nat} (start : p ∣ n) (prime : IsPrime p)
    (gt : 5 < p) (ordinary : p ≠ 53) (active : p % 11 ≠ 1) (absent : ¬ 11 ∣ n)
    (close : ∀ q : Nat, IsPrime q → 5 < q → q ≠ 53 → q ∣ n → (q+1)/2 ∣ n) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ (∀ i : Nat, i < k → IsPrime (halfIter i p)) ∧
      halfIter k p ∣ n ∧ 1 < halfIter k p ∧ ¬ IsPrime (halfIter k p) := by
  apply first_composite_of_strike start prime gt ordinary (by decide : 0 < 11) absent close
  let r : Fin 11 := ⟨p % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨j, strike⟩ := strike_table r active
  exact ⟨j.val, by have := j.isLt; omega, strike⟩

end PrimeHalfDescent
