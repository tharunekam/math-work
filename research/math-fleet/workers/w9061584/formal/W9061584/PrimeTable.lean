import W9061584.Evaluator

namespace W9061584.Search

/-- Bounded binary search; every asserted positive lookup is separately checked. -/
def locateLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    if hi ≤ lo then lo else
    let mid := (lo+hi)/2
    if primeAt mid < p then locateLoop p f (mid+1) hi else locateLoop p f lo mid

def locate (p : ℕ) : ℕ := locateLoop p 12 0 primes.size

theorem table_size : primes.size = 901 := by decide +kernel

private theorem table_primes : ∀ i : Fin 901, (primeAt i.val).Prime := by
  set_option maxRecDepth 8192 in decide +kernel

private theorem table_adjacent : ∀ i : Fin 900, primeAt i.val < primeAt (i.val+1) := by
  set_option maxRecDepth 8192 in decide +kernel

theorem primeAt_prime {i : ℕ} (hi : i < primes.size) : (primeAt i).Prime :=
  table_primes ⟨i, by rwa [table_size] at hi⟩

theorem primeAt_adjacent {i : ℕ} (hi : i+1 < primes.size) : primeAt i < primeAt (i+1) :=
  table_adjacent ⟨i, by rw [table_size] at hi; omega⟩

theorem primeAt_strict {i j : ℕ} (hij : i<j) (hj : j<primes.size) :
    primeAt i < primeAt j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i
      exact primeAt_adjacent hj
    exact (ih (by omega) (by omega)).trans (primeAt_adjacent hj)

theorem primeAt_cap {i : ℕ} (hi : i<primes.size) : primeAt i ≤ 7001 := by
  have last : primeAt 900 = 7001 := by decide +kernel
  rw [←last]
  by_cases he : i=900
  · simp [he]
  rw [table_size] at hi
  exact (primeAt_strict (by omega) (by rw [table_size]; omega)).le

def lookupOK (q : ℕ) : Bool :=
  if q≤7001 ∧ q.Prime then decide (locate q < primes.size ∧ primeAt (locate q)=q) else true

set_option maxRecDepth 16384 in
private theorem lookup_blocks : ∀ j : Fin 28, ∀ k : Fin 256,
    lookupOK (j.val*256+k.val) = true := by
  decide +kernel

theorem prime_index {q : ℕ} (hq : q.Prime) (hcap : q ≤ 7001) :
    locate q < primes.size ∧ primeAt (locate q)=q := by
  let j : Fin 28 := ⟨q/256, by omega⟩
  let k : Fin 256 := ⟨q%256, Nat.mod_lt _ (by decide)⟩
  have he : j.val*256+k.val=q := by dsimp [j,k]; omega
  have h := lookup_blocks j k
  rw [he] at h
  simpa [lookupOK,hq,hcap] using h

/-- If p has not previously occurred, positive table entry i is a prime no greater than p.
The case of p above the complete table range uses the certified final entry. -/
theorem primeAt_barrier {p i : ℕ} (hp : p.Prime)
    (before : ∀ k, k<i → primeAt k ≠ p) (hlo : 2≤primeAt i) :
    (primeAt i).Prime ∧ primeAt i ≤ p := by
  have hi : i<primes.size := by
    by_contra! h
    have hz : primeAt i=0 := by
      simp [primeAt, Array.getElem?_eq_none h]
    omega
  refine ⟨primeAt_prime hi, ?_⟩
  by_cases hc : p≤7001
  · obtain ⟨hj, he⟩ := prime_index hp hc
    have hij : i≤locate p := by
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
    (least : ∀ q : ℕ, q.Prime → q ∣ r → p≤q) (hpow : p^(max 3 m) ≤ r)
    (fuel i : ℕ) (before : ∀ k, k<i → primeAt k ≠ p) {q : ℕ}
    (hfind : smallFactor r m fuel i = some q) : q=p := by
  induction fuel generalizing i with
  | zero => simp [smallFactor] at hfind
  | succ f ih =>
    by_cases invalid : primeAt i<2
    · simp [smallFactor, invalid] at hfind
    obtain ⟨hprime, hle⟩ := primeAt_barrier hp before (by omega)
    have room : ¬ r < (primeAt i)^(max 3 m) :=
      not_lt_of_ge ((Nat.pow_le_pow_left hle _).trans hpow)
    by_cases hit : r % primeAt i=0
    · have eqp : primeAt i=p :=
        le_antisymm hle (least _ hprime (Nat.dvd_of_mod_eq_zero hit))
      have he : primeAt i=q := by simpa [smallFactor,invalid,room,hit] using hfind
      exact he.symm.trans eqp
    · have next : smallFactor r m f (i+1) = some q := by
        simpa [smallFactor,invalid,room,hit] using hfind
      refine ih (i+1) ?_ next
      intro k hk
      by_cases he : k=i
      · subst k
        intro eqp
        apply hit
        rw [eqp]
        exact Nat.mod_eq_zero_of_dvd hpR
      · exact before k (by omega)

theorem primeScan_exhaustion (cont : ℕ → ℕ → ℕ → Bool) (a s left fuel i : ℕ)
    (hfloor : ∀ j, i≤j → j+left+1≤primes.size → viable a s j (left+1)=true) :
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
