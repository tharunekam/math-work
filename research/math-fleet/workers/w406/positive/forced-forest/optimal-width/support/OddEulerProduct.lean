import MathFleet.W406.TraceRatio
import Mathlib.Data.Nat.Prime.Basic

/-! On strictly decreasing lists of odd primes the Euler product
`∏ (p+1)/p` determines its entire list. Its greatest prime cannot occur
in a smaller denominator or in any numerator of the same list. -/
namespace MathFleet.W406.TraceRatio

inductive OddPrimes : List ℕ → Prop
  | nil : OddPrimes []
  | cons {p : ℕ} {ps : List ℕ} (prime : p.Prime) (odd : p % 2 = 1)
      (less : ∀ r ∈ ps, r < p) (tail : OddPrimes ps) : OddPrimes (p::ps)

private theorem no_successor_divisor {p r : ℕ} (prime : p.Prime)
    (pOdd : p % 2 = 1) (rOdd : r % 2 = 1) (small : r ≤ p) : ¬p ∣ r+1 := by
  rintro ⟨k,hk⟩
  have pos := prime.one_lt
  have kpos : 0 < k := by
    by_contra! h
    have zero : k = 0 := by omega
    rw [zero, Nat.mul_zero] at hk
    omega
  have ktwo : k < 2 := by
    by_contra! h
    have lower := Nat.mul_le_mul_left p h
    omega
  have one : k = 1 := by omega
  rw [one, Nat.mul_one] at hk
  omega

private theorem no_numerator_divisor {p : ℕ} {qs : List ℕ} (prime : p.Prime)
    (odd : p % 2 = 1) (good : OddPrimes qs) (small : ∀ r ∈ qs, r ≤ p) :
    ¬p ∣ numerators qs := by
  induction good with
  | nil => exact prime.not_dvd_one
  | @cons q qs pq oq below tail ih =>
    intro div
    have factor : p ∣ (q+1)*numerators qs := div
    rcases prime.dvd_mul.mp factor with bad | bad
    · exact no_successor_divisor prime odd oq (small q (List.mem_cons_self ..)) bad
    · exact ih (fun r hr => small r (List.mem_cons_of_mem _ hr)) bad

private theorem no_denominator_divisor {p : ℕ} {qs : List ℕ} (prime : p.Prime)
    (good : OddPrimes qs) (smaller : ∀ r ∈ qs, r < p) : ¬p ∣ denominators qs := by
  induction good with
  | nil => exact prime.not_dvd_one
  | @cons q qs pq oq below tail ih =>
    intro div
    have factor : p ∣ q*denominators qs := div
    rcases prime.dvd_mul.mp factor with bad | bad
    · have upper := Nat.le_of_dvd pq.pos bad
      have lower := smaller q (List.mem_cons_self ..)
      omega
    · exact ih (fun r hr => smaller r (List.mem_cons_of_mem _ hr)) bad

private theorem exclude_smaller {p : ℕ} {ps qs : List ℕ} (left : OddPrimes qs)
    (right : OddPrimes (p::ps)) (smaller : ∀ r ∈ qs, r < p)
    (same : numerators qs * denominators (p::ps) = numerators (p::ps) * denominators qs) :
    False := by
  cases right with
  | cons prime odd below tail =>
    have divides : p ∣ denominators (p::ps) := ⟨denominators ps,rfl⟩
    have both : p ∣ numerators qs * denominators (p::ps) := dvd_mul_of_dvd_right divides _
    rw [same] at both
    rcases prime.dvd_mul.mp both with bad | bad
    · apply no_numerator_divisor prime odd (OddPrimes.cons prime odd below tail) _ bad
      intro r hr
      rcases List.mem_cons.mp hr with rfl | member
      · exact Nat.le_refl _
      · exact (below r member).le
    · exact no_denominator_divisor prime left smaller bad

/-- Equality of the two rational products is written without division. -/
theorem odd_euler_product_injective {as bs : List ℕ} (left : OddPrimes as)
    (right : OddPrimes bs)
    (same : numerators as * denominators bs = numerators bs * denominators as) : as = bs := by
  induction left generalizing bs with
  | nil =>
    cases right with
    | nil => rfl
    | cons prime odd below tail =>
      exact (exclude_smaller OddPrimes.nil (.cons prime odd below tail)
        (by intro r hr; simp at hr) same).elim
  | @cons p ps hp op before tail ih =>
    cases right with
    | nil =>
      exact (exclude_smaller OddPrimes.nil (.cons hp op before tail)
        (by intro r hr; simp at hr) same.symm).elim
    | @cons q qs hq oq below rest =>
      have head : p = q := by
        apply Nat.le_antisymm
        · by_contra! h
          apply exclude_smaller (.cons hq oq below rest) (.cons hp op before tail) _ same.symm
          intro r hr
          rcases List.mem_cons.mp hr with rfl | member
          · exact h
          · exact Nat.lt_trans (below r member) h
        · by_contra! h
          apply exclude_smaller (.cons hp op before tail) (.cons hq oq below rest) _ same
          intro r hr
          rcases List.mem_cons.mp hr with rfl | member
          · exact h
          · exact Nat.lt_trans (before r member) h
      subst q
      have scaled : (numerators ps * denominators qs) * ((p+1)*p) =
          (numerators qs * denominators ps) * ((p+1)*p) := by
        change ((p+1)*numerators ps)*(p*denominators qs) =
          ((p+1)*numerators qs)*(p*denominators ps) at same
        calc
          _ = ((p+1)*numerators ps)*(p*denominators qs) := by ac_rfl
          _ = ((p+1)*numerators qs)*(p*denominators ps) := same
          _ = _ := by ac_rfl
      have pos : 0 < (p+1)*p := Nat.mul_pos (Nat.succ_pos _) hp.pos
      have eq := Nat.le_antisymm (Nat.le_of_mul_le_mul_right scaled.le pos)
        (Nat.le_of_mul_le_mul_right scaled.ge pos)
      exact congrArg (List.cons p) (ih rest eq)


/-- The numerical ratio at a vertex already determines its prime history.
The two traces may use unrelated prices and cutoffs. -/
theorem Trace.equal_ratio_history {n₀ d₀ a b c d : ℕ} {ps qs : List ℕ}
    (left : Trace n₀ d₀ a b ps) (right : Trace n₀ d₀ c d qs)
    (start : 0 < n₀) (bp : 0 < b) (dp : 0 < d)
    (psPrimes : OddPrimes ps) (qsPrimes : OddPrimes qs) (ratio : a*d = c*b) :
    ps = qs := by
  apply odd_euler_product_injective psPrimes qsPrimes
  have common :
      (numerators ps * denominators qs) * (b*d*n₀) =
      (numerators qs * denominators ps) * (b*d*n₀) := by
    calc
      _ = (b*(n₀*numerators ps)) * (d*denominators qs) := by ac_rfl
      _ = (a*(d₀*denominators ps)) * (d*denominators qs) := by rw [left.balance]
      _ = (a*d) * (d₀*(denominators ps*denominators qs)) := by ac_rfl
      _ = (c*b) * (d₀*(denominators ps*denominators qs)) := by rw [ratio]
      _ = (c*(d₀*denominators qs)) * (b*denominators ps) := by ac_rfl
      _ = (d*(n₀*numerators qs)) * (b*denominators ps) := by rw [right.balance]
      _ = _ := by ac_rfl
  have pos := Nat.mul_pos (Nat.mul_pos bp dp) start
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right common.le pos)
    (Nat.le_of_mul_le_mul_right common.ge pos)

#print axioms Trace.equal_ratio_history

#print axioms odd_euler_product_injective
end MathFleet.W406.TraceRatio
