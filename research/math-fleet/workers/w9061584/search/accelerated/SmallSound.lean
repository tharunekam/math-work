import W9061584.TailLink
import W9061584.StrideSound

namespace W9061584.Search
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Below the true least prime, the table contains only certified primes or its end marker. -/
def PrimeBarrier (p : ℕ) : Prop :=
  ∀ i, (∀ j < i, primeAt j ≠ p) → 2 ≤ primeAt i →
    (primeAt i).Prime ∧ primeAt i ≤ p

theorem smallFactor_correct {r m p : ℕ} (barrier : PrimeBarrier p)
    (hd : p ∣ r) (hmin : ∀ u, u.Prime → u < p → ¬u ∣ r)
    (hcap : p^(max 3 m) ≤ r) (f i : ℕ) (before : ∀ j < i, primeAt j ≠ p) :
    ∀ v, smallFactor r m f i = some v → v = p := by
  induction f generalizing i with
  | zero => simp [smallFactor]
  | succ f ih =>
    intro v hv
    rw [smallFactor] at hv
    split at hv
    · cases hv
    rename_i hn
    have h := barrier i before (by omega)
    have hl := Nat.pow_le_pow_left h.2 (max 3 m)
    have hbound : ¬(r < (primeAt i)^(max 3 m)) := by omega
    rw [if_neg hbound] at hv
    split at hv
    · rename_i hm
      have hdiv := Nat.dvd_of_mod_eq_zero hm
      have heq : primeAt i = p := by
        by_contra ne
        exact hmin _ h.1 (by omega) hdiv
      simpa [heq] using hv.symm
    · rename_i hm
      apply ih (i+primeStride r i) _ v hv
      have hp : 1 < p := by
        have two : 2 ≤ primeAt 0 := by decide +kernel
        have hb := (barrier 0 (by omega) two).2
        omega
      exact stride_before hd hp before hm

theorem tail_cube_or_pair {p e m r z : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 1 ≤ e) (h : TailFactors (p+1) (m+1) r z) :
    p^(max 3 (m+2)) ≤ p^e*r ∨
      (m=0 ∧ ∀ lo ≤ p, squarefreePairPossible (p^e*r) (geomSum p e*z) lo = true) := by
  by_cases hm : 1 ≤ m
  · left
    have ht : TailFactors p (m+2) (p^e*r) (geomSum p e*z) :=
      TailFactors.cons hp ho (by omega) he h
    rw [max_eq_right (by omega : 3 ≤ m+2)]
    exact ht.bounds.1
  · have hm0 : m=0 := by omega
    subst m
    cases h with
    | @cons _ q f _ y w hq hoq hpq hf hy =>
      cases hy
      simp only [Nat.mul_one]
      by_cases hed : 2 ≤ e ∨ 2 ≤ f
      · left
        exact W9061584.Cofactor.repeated_pair_cube hp.pos (by omega) he hf hed
      · have h1 : e=1 := by omega
        have h2 : f=1 := by omega
        subst e; subst f
        right
        refine ⟨trivial,?_⟩
        intro lo hlo
        simpa [geomSum,geomTail] using squarefreePair_possible (q:=q) hlo (by omega)

end W9061584.Search
