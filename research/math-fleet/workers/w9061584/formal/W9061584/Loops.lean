import W9061584.Evaluator

namespace W9061584.Search

/-- When every earlier prime floor can still contain a model, an accepted scan
has checked the entire power loop for the actual prime index. -/
theorem primeScan_visit (cont : ℕ → ℕ → ℕ → Bool) (a s left target : ℕ)
    (fuel i : ℕ) (hit : i ≤ target)
    (floors : ∀ j, i ≤ j → j ≤ target → viable a s j (left+1) = true)
    (accept : primeScan cont a s left fuel i = true) :
    powerScan (fun aa ss => cont aa ss (target+1)) (primeAt target) (primeAt (target+1))
      a s (target+1) left 74 (primeAt target) (primeAt target+1) = true := by
  induction fuel generalizing i with
  | zero => simp [primeScan] at accept
  | succ f ih =>
    by_cases bad : primes.size < i+left+1
    · simp [primeScan, bad] at accept
    have both :
        powerScan (fun aa ss => cont aa ss (i+1)) (primeAt i) (primeAt (i+1))
          a s (i+1) left 74 (primeAt i) (primeAt i+1) = true ∧
        primeScan cont a s left f (i+1) = true := by
      simpa [primeScan, bad, floors i (le_refl _) hit] using accept
    by_cases he : i=target
    · subst target
      exact both.1
    exact ih (i+1) (by omega) (fun j hj hx => floors j (by omega) hx) both.2

/-- A concrete exponent furnished by an actual factorization is checked if
its earlier partial prime powers cannot cross a valid terminating bound. -/
theorem powerScan_visit (cont : ℕ → ℕ → Bool) (p next a s idx left last : ℕ)
    (P G : ℕ → ℕ) (growP : ∀ j, P (j+1)=P j*p) (growG : ∀ j, G (j+1)=G j*p+1)
    (final : viable (a*P last) (s*G last) idx left = true)
    (fuel start : ℕ) (hstart : start ≤ last)
    (fits : ∀ j, start ≤ j → j ≤ last →
      a*P j < limit ∧ s*G j < 2*(a*P j) ∧ a*P j*next^left < limit)
    (accept : powerScan cont p next a s idx left fuel (P start) (G start) = true) :
    cont (a*P last) (s*G last) = true := by
  induction fuel generalizing start with
  | zero => simp [powerScan] at accept
  | succ f ih =>
    obtain ⟨hl,hs,ht⟩ := fits start (le_refl _) hstart
    have noStop : ¬(limit ≤ a*P start ∨ 2*(a*P start) ≤ s*G start ∨
      limit ≤ a*P start*next^left) := by omega
    have both :
        (!viable (a*P start) (s*G start) idx left || cont (a*P start) (s*G start)) = true ∧
        powerScan cont p next a s idx left f (P start*p) (G start*p+1) = true := by
      simpa [powerScan, noStop] using accept
    by_cases he : start=last
    · subst start
      simpa [final] using both.1
    have nextAccept : powerScan cont p next a s idx left f (P (start+1)) (G (start+1)) = true := by
      simpa only [growP, growG] using both.2
    exact ih (start+1) (by omega) (fun j hj hx => fits j (by omega) hx) nextAccept

end W9061584.Search
