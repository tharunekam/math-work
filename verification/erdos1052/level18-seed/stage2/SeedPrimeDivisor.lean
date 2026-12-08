import SeedGCD

/-! An ordinary prime divisor of every eligible level-18 seed successor. -/
namespace SeedPrimeDivisor

private theorem prime_factor (n : Nat) (hn : 1 < n) :
    ∃ p, 1 < p ∧ p ∣ n ∧ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ d ∈ List.range n, 1 < d ∧ d ∣ n
    · obtain ⟨d, mem, hd, divides⟩ := small
      obtain ⟨p, hp, pd, prime⟩ := ih d (List.mem_range.mp mem) hd
      exact ⟨p, hp, Nat.dvd_trans pd divides, prime⟩
    · refine ⟨n, hn, Nat.dvd_refl _, ?_⟩
      intro d dn
      have bound := Nat.le_of_dvd (show 0 < n by omega) dn
      have nz : d ≠ 0 := by
        intro eq
        subst d
        have := Nat.zero_dvd.mp dn
        omega
      by_cases equals : d = n
      · exact Or.inr equals
      · by_cases one : d = 1
        · exact Or.inl one
        · exact False.elim (small ⟨d, List.mem_range.mpr (by omega), by omega, dn⟩)

private theorem strip_53 (n : Nat) (positive : 0 < n) (not_power : ∀ s : Nat, n ≠ 53^s) :
    ∃ t, 1 < t ∧ t ∣ n ∧ ¬ 53 ∣ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases divides : 53 ∣ n
    · obtain ⟨m, eqn⟩ := divides
      have smaller : m < n := by omega
      have mpos : 0 < m := by omega
      have no_power : ∀ s : Nat, m ≠ 53^s := by
        intro s eq
        apply not_power (s+1)
        rw [eqn, eq, Nat.pow_succ, Nat.mul_comm 53]
      obtain ⟨t, ht, tm, coprime⟩ := ih m smaller mpos no_power
      exact ⟨t, ht, Nat.dvd_trans tm ⟨53, eqn.trans (Nat.mul_comm 53 m)⟩, coprime⟩
    · have ne : n ≠ 1 := not_power 0
      exact ⟨n, by omega, Nat.dvd_refl _, divides⟩

/-- Every nontrivial divisor of the cubic seed sum that is 1 modulo 4 has a successor
with a prime divisor different from 2 and 53. Primality is stated by its divisors. -/
theorem exists_ordinary_prime {q : Nat} (hq : 1 < q) (seed : q ∣ 53^786432 + 1)
    (residue : q % 4 = 1) :
    ∃ p, 1 < p ∧ p ∣ q+1 ∧ p ≠ 2 ∧ p ≠ 53 ∧ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  let m := (q+1)/2
  have half : q+1 = 2*m := by dsimp [m]; omega
  have positive : 0 < m := by omega
  have odd : ¬ 2 ∣ m := by
    rintro ⟨a, ha⟩
    omega
  have not_power : ∀ s : Nat, m ≠ 53^s := by
    intro s eq
    exact SeedGCD.no_power_successor hq seed (half.trans (congrArg (fun x => 2*x) eq))
  obtain ⟨t, ht, tm, free⟩ := strip_53 m positive not_power
  obtain ⟨p, hp, pt, prime⟩ := prime_factor t ht
  have pm := Nat.dvd_trans pt tm
  have mq : m ∣ q+1 := ⟨2, half.trans (Nat.mul_comm 2 m)⟩
  exact ⟨p, hp, Nat.dvd_trans pm mq, fun e => odd (e ▸ pm), fun e => free (e ▸ pt), prime⟩

end SeedPrimeDivisor
