module
public import Mathlib.Data.Nat.Factors
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace SmoothRoughPartition

/-- Split a product of primes at an arbitrary cutoff, retaining multiplicities. -/
private theorem split_prod (B : ℕ) (l : List ℕ) :
    l.prod = (l.filter (fun q => decide (q ≤ B))).prod *
      (l.filter (fun q => decide (B < q))).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ≤ B
    · simpa [ha, Nat.not_lt.mpr ha, Nat.mul_assoc] using congrArg (a * ·) ih
    · have less := Nat.lt_of_not_ge ha
      simpa [ha, less, Nat.mul_left_comm, Nat.mul_assoc] using congrArg (a * ·) ih

/-- A prime divisor of a product of primes occurs in the list. -/
private theorem prime_mem {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (pr : ∀ q ∈ l, q.Prime) (hd : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
  | cons a l ih =>
    rcases hp.dvd_mul.mp hd with first | rest
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a List.mem_cons_self)).mp first))
    · exact List.mem_cons_of_mem a (ih (fun q hq => pr q (List.mem_cons_of_mem a hq)) rest)

/-- Every nonzero integer has a coprime factorization into its complete small-prime
part and its large-prime part. The cutoff also applies when one of the parts is 1. -/
theorem partition (m B : ℕ) (hm : m ≠ 0) :
    ∃ s t : ℕ, m = s * t ∧ s.Coprime t ∧
      (∀ q : ℕ, q.Prime → q ∣ s → q ≤ B) ∧
      (∀ q : ℕ, q.Prime → q ∣ t → B < q) := by
  let l := m.primeFactorsList
  let small := l.filter (fun q => decide (q ≤ B))
  let large := l.filter (fun q => decide (B < q))
  have each : ∀ q ∈ l, Nat.Prime q := fun _ hq => Nat.prime_of_mem_primeFactorsList hq
  have low : ∀ q : ℕ, q.Prime → q ∣ small.prod → q ≤ B := by
    intro q hp hd
    have hq := prime_mem hp small (fun r hr => each r (List.mem_filter.mp hr).1) hd
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  have high : ∀ q : ℕ, q.Prime → q ∣ large.prod → B < q := by
    intro q hp hd
    have hq := prime_mem hp large (fun r hr => each r (List.mem_filter.mp hr).1) hd
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  exact ⟨small.prod, large.prod, (Nat.prod_primeFactorsList hm).symm.trans (split_prod B l),
    Nat.coprime_of_dvd (fun q hp hs ht => (Nat.not_lt.mpr (low q hp hs)) (high q hp ht)), low, high⟩

#print axioms partition
end SmoothRoughPartition
