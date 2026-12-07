import W9061584.SmallSound
import W9061584.PrimeTableBlocks

namespace W9061584.Search

theorem table_size : primes.size = 901 := by decide +kernel

theorem primeAt_prime {i : ℕ} (hi : i < primes.size) : (primeAt i).Prime := by
  rw [table_size] at hi
  have h := prime_valid (i := i) (by omega)
  rw [entryOK, if_pos hi] at h
  exact (of_decide_eq_true h).1

theorem primeAt_adjacent {i : ℕ} (hi : i+1 < primes.size) : primeAt i < primeAt (i+1) := by
  rw [table_size] at hi
  have h := prime_valid (i := i) (by omega)
  rw [entryOK, if_pos (by omega : i < 901)] at h
  exact (of_decide_eq_true h).2 hi

theorem primeAt_strict {i j : ℕ} (hij : i < j) (hj : j < primes.size) :
    primeAt i < primeAt j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i
      exact primeAt_adjacent hj
    exact (ih (by omega) (by omega)).trans (primeAt_adjacent hj)

theorem primeAt_cap {i : ℕ} (hi : i < primes.size) : primeAt i ≤ 7001 := by
  have last : primeAt 900 = 7001 := by decide +kernel
  rw [←last]
  by_cases he : i=900
  · simp [he]
  rw [table_size] at hi
  exact (primeAt_strict (by omega) (by rw [table_size]; omega)).le

theorem prime_index {q : ℕ} (hq : q.Prime) (hcap : q ≤ 7001) :
    locate q < primes.size ∧ primeAt (locate q) = q := by
  have h := cover_valid hcap
  have good : ¬ (q < 2 ∨ 7001 < q) := by have := hq.two_le; omega
  unfold lookupOK at h
  rw [if_neg good] at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hd, hlt, hz⟩ := of_decide_eq_true h
    have hv := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hz)
    omega

/-- If p has not previously occurred, positive table entry i is a prime no greater than p.
The case of p above the complete table range uses the certified final entry. -/
theorem primeAt_barrier {p i : ℕ} (hp : p.Prime)
    (before : ∀ k, k < i → primeAt k ≠ p) (hlo : 2 ≤ primeAt i) :
    (primeAt i).Prime ∧ primeAt i ≤ p := by
  have hi : i < primes.size := by
    by_contra! h
    have hz : primeAt i=0 := by
      simp [primeAt, show ¬ i < primes.size by omega]
    omega
  refine ⟨primeAt_prime hi, ?_⟩
  by_cases hc : p ≤ 7001
  · obtain ⟨hj, he⟩ := prime_index hp hc
    have hij : i ≤ locate p := by
      by_contra! bad
      exact before _ bad he
    by_cases hEq : i=locate p
    · exact le_of_eq (by simpa [hEq] using he)
    rw [←he]
    exact (primeAt_strict (by omega) hj).le
  · exact (primeAt_cap hi).trans (by omega)

/-- For a real cofactor with minimum prime factor p within the cube or m-th-power cap,
a successful numerical factor selection must return precisely p. Fuel or table exhaustion
retains the conservative return value none. -/
theorem smallFactor_finds {r m p : ℕ} (hp : p.Prime) (hpR : p ∣ r)
    (least : ∀ q : ℕ, q.Prime → q ∣ r → p ≤ q) (hpow : p^(max 3 m) ≤ r)
    (fuel i : ℕ) (before : ∀ k, k < i → primeAt k ≠ p) {q : ℕ}
    (hfind : smallFactor r m fuel i = some q) : q=p := by
  exact smallFactor_correct (fun j hprev hlo => primeAt_barrier hp hprev hlo)
    hpR (fun u hu hup hd => (not_lt_of_ge (least u hu hd)) hup) hpow fuel i before q hfind

theorem primeScan_exhaustion (cont : ℕ → ℕ → ℕ → Bool) (a s left fuel i : ℕ)
    (hfloor : ∀ j, i ≤ j → j+left+1 ≤ primes.size → viable a s j (left+1)=true) :
    primeScan cont a s left fuel i = false := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    by_cases done : primes.size < i+left+1
    · simp [primeScan,done]
    have yes := hfloor i (le_refl _) (by omega)
    have hn := ih (i+1) (fun j hj hc => hfloor j (by omega) hc)
    simp [primeScan,done,yes,hn]

end W9061584.Search
