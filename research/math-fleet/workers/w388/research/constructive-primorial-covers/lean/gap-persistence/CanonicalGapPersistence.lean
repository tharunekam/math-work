import FormalConjectures.ErdosProblems.«854»
import Mathlib.NumberTheory.PrimeCounting
import GapPrimeDivisors

namespace W388GapPersistence

theorem canonical_gap_iff {m d : Nat} :
    d ∈ Erdos854.gapSet m ↔ ∃ a b, IsGap m a b ∧ d=b-a := by
  have sorted : (Erdos235.coprimeList m).Pairwise (· < ·) :=
    Finset.sortedLT_sort _
  have entries : ∀ n, n ∈ Erdos235.coprimeList m ↔ n<m ∧ m.Coprime n := by
    intro n
    simp [Erdos235.coprimeList]
  change d ∈ (W388GapAdjacency.differences (Erdos235.coprimeList m)).toFinset ↔ _
  rw [List.mem_toFinset]
  exact gap_iff _ sorted entries

/-- The finite catalogue uses ordinary consecutive pairs in the sorted interval
    below the modulus. All such gap values persist when an unused odd prime
    is appended. The three-copy witness does not require cyclic closure. -/
theorem gapSet_mul_prime {m q : Nat} (prime : q.Prime) (odd : 3 ≤ q)
    (fresh : ¬ q ∣ m) : Erdos854.gapSet m ⊆ Erdos854.gapSet (m*q) := by
  intro d hd
  obtain ⟨a,b,old,eq⟩ := canonical_gap_iff.mp hd
  obtain ⟨i,_,newGap⟩ := lift_of_prime_divisors old odd prime.eq_one_or_self_of_dvd fresh
  exact canonical_gap_iff.mpr ⟨a+i*m,b+i*m,newGap,by omega⟩

/-- Every catalogue gap already present at one primorial occurs at its successor. -/
theorem primorial_gap_succ (k : Nat) (positive : 1 ≤ k) :
    Erdos854.gapSet (Erdos854.kthPrimorial k) ⊆
      Erdos854.gapSet (Erdos854.kthPrimorial (k+1)) := by
  let p := Nat.nth Nat.Prime k
  have pp : p.Prime := Nat.prime_nth_prime k
  have bound : 3 ≤ p := by
    have h := Nat.add_two_le_nth_prime k
    change 3 ≤ Nat.nth Nat.Prime k
    omega
  have fresh : ¬ p ∣ Erdos854.kthPrimorial k := by
    intro h
    obtain ⟨j,hj,dvd⟩ := (pp.prime.dvd_finsetProd_iff _).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_nth_prime j)).mp dvd
    have lt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Finset.mem_range.mp hj)
    exact Nat.ne_of_lt lt eq.symm
  simpa only [Erdos854.kthPrimorial, Finset.prod_range_succ] using gapSet_mul_prime pp bound fresh

/-- A gap verified at a primorial remains available at every later primorial. -/
theorem primorial_gap_persists {j k : Nat} (positive : 1 ≤ j) (later : j ≤ k) :
    Erdos854.gapSet (Erdos854.kthPrimorial j) ⊆
      Erdos854.gapSet (Erdos854.kthPrimorial k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le later
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    exact fun _ h => primorial_gap_succ (j+n) (by omega) (ih h)

#print axioms primorial_gap_succ
#print axioms primorial_gap_persists
#print axioms canonical_gap_iff
#print axioms gapSet_mul_prime

end W388GapPersistence
