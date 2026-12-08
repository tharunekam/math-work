import lemmas.PrimitiveInertFactor

namespace PrimitiveSelector

private theorem primeCoprimeOfNotDvd {q a : Nat} (prime : PrimeByDivisors q)
    (h : ¬ q ∣ a) : q.Coprime a := by
  rcases prime.2 (q.gcd a) (Nat.gcd_dvd_left q a) with unit | eq
  · exact unit
  · exact False.elim (h (eq ▸ Nat.gcd_dvd_right q a))

private theorem fiveSum_odd_mod_three (k : Nat) : fiveSum (2 * k + 1) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k+1) + 1 = (2*k+1)+2 by omega]
    change (5 * (5 * fiveSum (2*k+1) + 1) + 1) % 3 = 1
    omega

private theorem leastReturn {b q n : Nat} (hn : 0 < n) (ret : b^n % q = 1) :
    ∃ r, 0 < r ∧ b^r % q = 1 ∧ ∀ t, 0 < t → b^t % q = 1 → r ≤ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ t, 0 < t ∧ t < n ∧ b^t % q = 1
    · obtain ⟨t, ht, hlt, hit⟩ := smaller
      exact ih t hlt ht hit
    · exact ⟨n, hn, ret, fun t ht hit => by
        by_cases h : n ≤ t
        · exact h
        · exact False.elim (smaller ⟨t, ht, by omega, hit⟩)⟩

private theorem leastReturnDvd {b q r n : Nat} (hq : 1 < q) (hr : 0 < r)
    (ret : b^r % q = 1) (minimal : ∀ t, 0 < t → b^t % q = 1 → r ≤ t)
    (hit : b^n % q = 1) : r ∣ n := by
  have repeated : (b^r)^(n/r) % q = 1 := by
    rw [Nat.pow_mod, ret, Nat.one_pow, Nat.mod_eq_of_lt hq]
  have rem : b^(n%r) % q = 1 := by
    calc
      b^(n%r) % q = ((b^r)^(n/r) * b^(n%r)) % q := by
        rw [Nat.mul_mod, repeated, Nat.one_mul, Nat.mod_mod]
      _ = b^n % q := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
      _ = 1 := hit
  by_cases zero : n % r = 0
  · exact Nat.dvd_of_mod_eq_zero zero
  · have := minimal (n%r) (by omega) rem
    have := Nat.mod_lt n hr
    omega

/-- Every prime p congruent to three modulo four has an inert successor q.
Its exact odd valuation occurs in 25^p-1, and p is the full return period
of 25 modulo q. The cofactor is coprime to q, and the next prime power
satisfies the bound used for the Chinese remainder modulus. -/
theorem existsInertSuccessor {p : Nat} (hp : PrimeByDivisors p) (hp4 : p % 4 = 3) :
    ∃ q k v : Nat, PrimeByDivisors q ∧ q % 4 = 3 ∧ q.Coprime v ∧
      25^p = 1 + q^(2*k+1)*v ∧ q^(2*k+2) ≤ 5^(2*p) ∧
      ∀ d : Nat, 25^d % q = 1 ↔ p ∣ d := by
  obtain ⟨q, prime, hq4, k, u, factor, indiv⟩ := fiveSum_hasOddInertFactor hp4
  have hq : 1 < q := prime.1
  have qF : q ∣ fiveSum p := by
    rw [factor, Nat.pow_succ]
    exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
  have size : q^(2*k+2) ≤ 5^(2*p) := by
    have modFour := (fiveSum_mod_four p).trans hp4
    have positive : 0 < fiveSum p := by omega
    have qle := Nat.le_of_dvd positive qF
    have powle := Nat.le_of_dvd positive (show q^(2*k+1) ∣ fiveSum p from ⟨u, factor⟩)
    have sumle : fiveSum p ≤ 5^p := by have := fiveSum_identity p; omega
    calc
      q^(2*k+2) = q^(2*k+1)*q := Nat.pow_succ _ _
      _ ≤ fiveSum p * fiveSum p := Nat.mul_le_mul powle qle
      _ ≤ 5^p * 5^p := Nat.mul_le_mul sumle sumle
      _ = 5^(2*p) := by rw [← Nat.pow_add]; congr 1; omega
  have noTwo : ¬ q ∣ 2 := by
    intro div
    have := Nat.le_of_dvd (by decide : 0 < 2) div
    omega
  have coTwo := primeCoprimeOfNotDvd prime noTwo
  have coFour : q.Coprime 4 := Nat.coprime_mul_iff_right.mpr ⟨coTwo, coTwo⟩
  have q4F : q ∣ 4 * fiveSum p := Nat.dvd_trans qF (Nat.dvd_mul_left _ _)
  have coLast : q.Coprime (4*fiveSum p+2) :=
    primeCoprimeOfNotDvd prime fun div => noTwo ((Nat.dvd_add_iff_right q4F).mpr div)
  let v := (4*u)*(4*fiveSum p+2)
  have unit : q.Coprime v := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨coFour, primeCoprimeOfNotDvd prime indiv⟩, coLast⟩
  have id : 25^p = 1 + q^(2*k+1)*v := by
    calc
      25^p = (5^p)^2 := by
        change (5^2)^p = _
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 2 p]
      _ = 1 + (4*fiveSum p)*(4*fiveSum p+2) := by
        rw [← fiveSum_identity]
        generalize 4 * fiveSum p = z
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul,
          Nat.mul_add, Nat.mul_one, Nat.mul_two]
        omega
      _ = 1 + q^(2*k+1)*v := by
        dsimp [v]
        have h : 4*fiveSum p = q^(2*k+1)*(4*u) := by rw [factor]; ac_rfl
        rw [← Nat.mul_assoc (q^(2*k+1)) (4*u) (4*fiveSum p+2), ← h]
  have hit : 25^p % q = 1 := by
    rw [id, Nat.pow_succ]
    have hd : q ∣ (q^(2*k)*q)*v := Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hq]
  have qne : q ≠ 3 := by
    intro he
    have odd : p = 2*(p/2)+1 := by omega
    have hf : fiveSum p % 3 = 1 := by
      have key := fiveSum_odd_mod_three (p/2)
      rwa [← odd] at key
    have dz : fiveSum p % q = 0 := Nat.mod_eq_zero_of_dvd qF
    rw [he] at dz
    omega
  have noThree : ¬ q ∣ 3 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have co24 : q.Coprime 24 := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨coFour, coTwo⟩, primeCoprimeOfNotDvd prime noThree⟩
  have noOne : 25 % q ≠ 1 := by
    intro h
    have split := Nat.div_add_mod 25 q
    have hd : q ∣ 24 := ⟨25/q, by omega⟩
    have self : q ∣ q.gcd 24 := Nat.dvd_gcd (Nat.dvd_refl q) hd
    change q.gcd 24 = 1 at co24
    rw [co24] at self
    have := Nat.le_of_dvd (by decide : 0 < 1) self
    omega
  obtain ⟨r, hr, ret, minimal⟩ := leastReturn (by have := hp.1; omega : 0 < p) hit
  have rdvd := leastReturnDvd hq hr ret minimal hit
  rcases hp.2 r rdvd with one | eq
  · subst r
    exact False.elim (noOne (by simpa using ret))
  · subst r
    refine ⟨q, k, v, prime, hq4, unit, id, size, fun d => ⟨leastReturnDvd hq hr ret minimal, ?_⟩⟩
    intro hd
    obtain ⟨j, rfl⟩ := hd
    rw [Nat.pow_mul, Nat.pow_mod, ret, Nat.one_pow, Nat.mod_eq_of_lt hq]

end PrimitiveSelector
