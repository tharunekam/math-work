import W9061584.PowerLink
import W9061584.Loops

namespace W9061584.Search

open W9061584.Sorted ArithmeticFunction

/-- A successful scan reaches the true least remaining prime and its exact exponent.
    All table entries before the returned index are smaller than every remaining prime. -/
theorem primeScan_rest (scan_barrier : ∀ p, p.Prime → PrimeBarrier p) (primeAt_prime : ∀ {i : ℕ}, i < primes.size → (primeAt i).Prime) {n a p : ℕ} {ps : List ℕ} (h : Rest n a (p::ps))
    (P : Problem n) (hn : ps ≠ []) (cont : ℕ → ℕ → ℕ → Bool) (fuel i : ℕ)
    (before : ∀ k < i, ∀ q ∈ p::ps, primeAt k < q)
    (accept : primeScan cont a (sigma 1 a) ps.length fuel i = true) :
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true := by
  induction fuel generalizing i with
  | zero => simp [primeScan] at accept
  | succ f ih =>
    by_cases overflow : primes.size < i+ps.length+1
    · simp [primeScan,overflow] at accept
    have hw : window i (p::ps).length := by
      intro k hk
      simp only [List.length_cons] at hk
      exact (primeAt_prime (i := i+k) (by omega)).two_le
    have hv : viable a (sigma 1 a) i (ps.length+1) = true := by
      simpa only [List.length_cons] using
        (viable_of_rest (n := n) (a := a) (i := i) (ps := p::ps)
          scan_barrier h P before hw)
    have both :
        powerScan (fun aa ss => cont aa ss (i+1)) (primeAt i) (primeAt (i+1))
          a (sigma 1 a) (i+1) ps.length 74 (primeAt i) (primeAt i+1) = true ∧
        primeScan cont a (sigma 1 a) ps.length f (i+1) = true := by
      simpa [primeScan,overflow,hv] using accept
    have hp := h.prime p (by simp)
    have hlo : 2 ≤ primeAt i := (primeAt_prime (i := i) (by omega)).two_le
    have hle := (scan_barrier p hp i
      (fun k hk => ne_of_lt (before k hk p (by simp))) hlo).2
    have sorted := (List.pairwise_cons.mp h.sorted).1
    by_cases hit : primeAt i = p
    · have tailBefore : ∀ k < i+1, ∀ q ∈ ps, primeAt k < q := by
        intro k hk q hq
        by_cases he : k=i
        · subst k
          rw [hit]
          exact sorted q hq
        · exact before k (by omega) q (List.mem_cons_of_mem _ hq)
      have remaining : 0 < ps.length := by
        cases ps with
        | nil => exact False.elim (hn rfl)
        | cons q qs => exact Nat.zero_lt_succ _
      have tailWindow : window (i+1) ps.length := by
        intro k hk
        exact (primeAt_prime (i := i+1+k) (by omega)).two_le
      have least : ∀ q ∈ ps, primeAt (i+1) ≤ q := by
        intro q hq
        exact (scan_barrier q (h.prime q (List.mem_cons_of_mem _ hq)) (i+1)
          (fun k hk => ne_of_lt (tailBefore k hk q hq))
          (primeAt_prime (i := i+1) (by omega)).two_le).2
      have final : viable (a*p^(n.factorization p))
          (sigma 1 a*powSum p (n.factorization p)) (i+1) ps.length = true := by
        rw [← h.sigma_mul_head]
        exact viable_of_rest (n := n) (a := a*p^(n.factorization p)) (i := i+1)
          (ps := ps) scan_barrier h.push P tailBefore tailWindow
      have powers : powerScan (fun aa ss => cont aa ss (i+1)) p (primeAt (i+1))
          a (sigma 1 a) (i+1) ps.length 74 (p^1) (powSum p 1) = true := by
        simpa only [hit,pow_one,powSum,Nat.one_mul] using both.1
      have checked := powerScan_visit (fun aa ss => cont aa ss (i+1)) p (primeAt (i+1))
        a (sigma 1 a) (i+1) ps.length (n.factorization p)
        (fun j => p^j) (powSum p) (fun j => pow_succ p j) (fun _ => rfl)
        final 74 1 (h.exp p (by simp))
        (fun k _ hk => power_extension_bounds h P hn hk least) powers
      refine ⟨i+1,tailBefore,?_⟩
      rw [h.sigma_mul_head]
      exact checked
    · apply ih (i+1) _ both.2
      intro k hk q hq
      by_cases he : k=i
      · subst k
        have less : primeAt i < p := lt_of_le_of_ne hle hit
        rcases List.mem_cons.mp hq with eqp | htail
        · simpa only [eqp] using less
        · exact less.trans (sorted q htail)
      · exact before k (by omega) q hq

theorem branch_hit (scan_barrier : ∀ p, p.Prime → PrimeBarrier p) (primeAt_prime : ∀ {i : ℕ}, i < primes.size → (primeAt i).Prime) {n a i p : ℕ} {ps : List ℕ} (cont : ℕ → ℕ → ℕ → Bool)
    (P : Problem n) (h : Rest n a (p::ps)) (hn : ps ≠ [])
    (before : ∀ k < i, ∀ q ∈ p::ps, primeAt k < q)
    (accept : primeScan cont a (sigma 1 a) ps.length primes.size i = true) :
    ∃ j, (∀ k < j, ∀ q ∈ ps, primeAt k < q) ∧
      cont (a*p^(n.factorization p)) (sigma 1 (a*p^(n.factorization p))) j = true :=
  primeScan_rest scan_barrier primeAt_prime h P hn cont primes.size i before accept

end W9061584.Search
