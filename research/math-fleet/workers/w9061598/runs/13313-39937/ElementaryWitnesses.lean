import Init

/-! # Prime-divisor witnesses for the disjoint cyclotomic layers -/

namespace E1052Simultaneous

/-- The standard positive-divisor characterization of a prime. -/
def IsPrimeDivisor (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_prime_divisor (a : Nat) (ha : 1 < a) :
    ∃ p, IsPrimeDivisor p ∧ p ∣ a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ d : Nat, d ∣ a ∧ d ≠ 1 ∧ d ≠ a
    · obtain ⟨d, hd, hd1, hda⟩ := h
      have hp : 0 < a := by omega
      have dl : d ≤ a := Nat.le_of_dvd hp hd
      have dz : d ≠ 0 := by
        intro e
        subst d
        have : a = 0 := Nat.zero_dvd.mp hd
        omega
      obtain ⟨p, hp', hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp', Nat.dvd_trans hpd hd⟩
    · refine ⟨a, ⟨ha, ?_⟩, Nat.dvd_refl _⟩
      intro d hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases he : d = a
        · exact Or.inr he
        · exact (h ⟨d, hd, h1, he⟩).elim

theorem two_elementary_prime_divisors {a b seeds : Nat} (ha : 1 < a) (hb : 1 < b)
    (hab : a.gcd b = 1) (has : a.gcd seeds = 1) (hbs : b.gcd seeds = 1) :
    ∃ q r : Nat, IsPrimeDivisor q ∧ IsPrimeDivisor r ∧ q ≠ r ∧
      q ∣ a ∧ r ∣ b ∧ ¬ q ∣ seeds ∧ ¬ r ∣ seeds := by
  obtain ⟨q, hq, hqa⟩ := exists_prime_divisor a ha
  obtain ⟨r, hr, hrb⟩ := exists_prime_divisor b hb
  have no_common {u v p : Nat} (hg : u.gcd v = 1) (hp : IsPrimeDivisor p)
      (hpu : p ∣ u) (hpv : p ∣ v) : False := by
    have hd := Nat.dvd_gcd hpu hpv
    rw [hg] at hd
    have he := Nat.eq_one_of_dvd_one hd
    exact (Nat.ne_of_gt hp.1) he
  refine ⟨q, r, hq, hr, ?_, hqa, hrb, ?_, ?_⟩
  · intro eq
    exact no_common hab hq hqa (eq ▸ hrb)
  · exact no_common has hq hqa
  · exact no_common hbs hr hrb

#print axioms two_elementary_prime_divisors

end E1052Simultaneous
