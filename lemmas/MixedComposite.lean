import MixedResidual

namespace MixedResidual

-- From the corresponding modulus-three lemma of the registered ancestor.
private theorem o25_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

-- From the corresponding modulus-three lemma of the registered ancestor.
private theorem o25_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega



abbrev Supported (n : ℕ) := ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → IsExceptional r

def Excluded (d : ℕ) : Prop :=
  ∀ {n m : ℕ}, Erdos1052.IsUnitaryPerfect n → Supported n →
    n.factorization 2 = 2*m → Odd m → d ∣ m → False

/-- A divisor in the class 2 modulo 3 contains an ordinary prime in that class.
Together with the permanent supplier 5 this would force 9 to divide n. -/
theorem composite {d F : ℕ} (seed : F ∣ 2^(2*d)+1) (res : F % 3 = 2)
    (cop : Nat.Coprime F (2*5*23*41*53*97)) : Excluded d := by
  intro n m h only hb om hd
  obtain ⟨q, pq, qF, q3⟩ := o25_exists_prime_two_mod_three res
  have avoid : ¬ q ∣ 2*5*23*41*53*97 := by
    intro bad
    have hg := Nat.dvd_gcd qF bad
    rw [Nat.coprime_iff_gcd_eq_one.mp cop] at hg
    exact pq.ne_one (Nat.dvd_one.mp hg)
  have q2 : q ≠ 2 := by rintro rfl; exact avoid (by decide)
  have q5 : q ≠ 5 := by rintro rfl; exact avoid (by decide)
  have ordinary : ¬ IsExceptional q := by
    rintro (rfl | rfl | rfl | rfl) <;> exact avoid (by decide)
  have mt := two_mem h hb om
  have mq := successor h mt pq q2 (index_edge hb om hd (qF.trans seed))
  have m5 := successor h mt (by decide : Nat.Prime 5) (by decide)
    (index_edge (d := 1) hb om (one_dvd m) (by decide : 5 ∣ 2^(2*1)+1))
  exact no_square only Nat.prime_three (by decide) (by decide)
    (double_edge h mq m5 q5 (ordinary_edge h only mq q2 ordinary (by omega : 3 ∣ q+1))
      (ordinary_edge h only m5 (by decide) (by decide) (by decide)))

end MixedResidual
