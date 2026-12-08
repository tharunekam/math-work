import Init

namespace SmoothChildAlternative

/-- Euclid's prime-divides-product property and the divisor characterization
are stated explicitly so the support argument can be replayed in Init. -/
structure PrimeRules (p : Nat) : Prop where
  two_le : 2 ≤ p
  splits : ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b
  divisors : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem hits_factor {p : Nat} (prime : PrimeRules p)
    (xs : List Nat) (h : p ∣ xs.prod) : ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil =>
    have bound := Nat.le_of_dvd (by decide : 0 < 1) h
    have := prime.two_le
    omega
  | cons a tail ih =>
    rcases prime.splits a tail.prod h with first | rest
    · exact ⟨a, List.mem_cons_self .., first⟩
    · obtain ⟨x, hx, dx⟩ := ih rest
      exact ⟨x, List.mem_cons_of_mem a hx, dx⟩

/-- A squarefree product of primes dividing an integer also divides that integer. -/
theorem product_dvd {E : Nat} (xs : List Nat) (distinct : xs.Nodup)
    (primes : ∀ p ∈ xs, PrimeRules p) (allowed : ∀ p ∈ xs, p ∣ E) : xs.prod ∣ E := by
  induction xs with
  | nil => simp
  | cons p tail ih =>
    have pd := primes p (List.mem_cons_self ..)
    obtain ⟨t, ht⟩ := ih (List.nodup_cons.mp distinct).2
      (fun q hq => primes q (List.mem_cons_of_mem p hq))
      (fun q hq => allowed q (List.mem_cons_of_mem p hq))
    have d : p ∣ tail.prod*t := ht ▸ allowed p (List.mem_cons_self ..)
    have notTail : ¬ p ∣ tail.prod := by
      intro divides
      obtain ⟨x, hx, px⟩ := hits_factor pd tail divides
      have xp := primes x (List.mem_cons_of_mem p hx)
      have pne : p ≠ 1 := by have := pd.two_le; omega
      have eq := (xp.divisors p px).resolve_left pne
      exact (List.nodup_cons.mp distinct).1 (eq ▸ hx)
    obtain ⟨u, hu⟩ := (pd.splits _ _ d).resolve_left notTail
    exact ⟨u, by rw [ht, hu, List.prod_cons]; ac_rfl⟩

/-- Missing both smoothness stages forces either a prime above C or two
different primes above B. Multiplicity would invalidate this conclusion. -/
theorem large_or_two {B C E : Nat} (xs : List Nat) (distinct : xs.Nodup)
    (primes : ∀ p ∈ xs, PrimeRules p)
    (covers : ∀ p ∈ xs, p ≤ B → p ∣ E)
    (stage_one : ¬ xs.prod ∣ E)
    (stage_two : ∀ p ∈ xs, B < p → p ≤ C → ¬ xs.prod ∣ E*p) :
    (∃ p ∈ xs, C < p) ∨ (∃ p ∈ xs, ∃ q ∈ xs, p ≠ q ∧ B < p ∧ B < q) := by
  apply Classical.byContradiction
  intro none
  have above : ∃ p ∈ xs, B < p := by
    apply Classical.byContradiction
    intro allSmall
    apply stage_one (product_dvd xs distinct primes ?_)
    intro p hp
    exact covers p hp (by
      apply Nat.le_of_not_gt
      exact fun gt => allSmall ⟨p, hp, gt⟩)
  obtain ⟨p, hp, gt⟩ := above
  have bound : p ≤ C := Nat.le_of_not_gt (fun over => none (Or.inl ⟨p,hp,over⟩))
  apply stage_two p hp gt bound (product_dvd xs distinct primes ?_)
  intro q hq
  by_cases eq : p=q
  · subst q
    exact Nat.dvd_mul_left _ _
  · have small : q ≤ B := Nat.le_of_not_gt (fun over => none (Or.inr ⟨p,hp,q,hq,eq,gt,over⟩))
    exact Nat.dvd_mul_right_of_dvd (covers q hq small) p

end SmoothChildAlternative
