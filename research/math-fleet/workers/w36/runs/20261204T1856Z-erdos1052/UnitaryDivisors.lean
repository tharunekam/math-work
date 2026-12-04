import FormalConjectures.ErdosProblems.«1052»

/-!
Elementary unitary divisor identities for Erdős 1052.
No conjecture or sorry-bearing theorem from the upstream problem is used.
-/

namespace Erdos1052.W36

/-- All unitary divisors, including the number itself when it is positive. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => d.Coprime (n / d)

@[simp] theorem mem_unitaryDivisors {n d : ℕ} :
    d ∈ unitaryDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [unitaryDivisors, Nat.mem_divisors, and_assoc]

theorem self_mem_unitaryDivisors {n : ℕ} (hn : 0 < n) :
    n ∈ unitaryDivisors n := by
  simp [hn.ne', Nat.div_self hn]

theorem properUnitaryDivisors_eq_erase {n : ℕ} (hn : 0 < n) :
    properUnitaryDivisors n = (unitaryDivisors n).erase n := by
  ext d
  simp only [properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, mem_unitaryDivisors]
  constructor
  · rintro ⟨⟨hdpos, hdlt⟩, hdvd, hcop⟩
    exact ⟨ne_of_lt hdlt, hdvd, hn.ne', hcop⟩
  · rintro ⟨hdne, hdvd, hn0, hcop⟩
    have hdpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdvd, hn0⟩)
    have hdle := Nat.le_of_dvd hn hdvd
    exact ⟨⟨hdpos, lt_of_le_of_ne hdle hdne⟩, hdvd, hcop⟩

theorem sum_unitaryDivisors_eq_sum_proper_add_self {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ unitaryDivisors n, d = (∑ d ∈ properUnitaryDivisors n, d) + n := by
  rw [properUnitaryDivisors_eq_erase hn]
  exact (Finset.sum_erase_add _ _ (self_mem_unitaryDivisors hn)).symm

theorem isUnitaryPerfect_iff_sum_unitaryDivisors {n : ℕ} :
    IsUnitaryPerfect n ↔ 0 < n ∧ ∑ d ∈ unitaryDivisors n, d = 2 * n := by
  constructor
  · rintro ⟨hsum, hn⟩
    refine ⟨hn, ?_⟩
    rw [sum_unitaryDivisors_eq_sum_proper_add_self hn, hsum, two_mul]
  · rintro ⟨hn, hsum⟩
    refine ⟨?_, hn⟩
    rw [sum_unitaryDivisors_eq_sum_proper_add_self hn, two_mul] at hsum
    exact Nat.add_right_cancel hsum

end Erdos1052.W36

#print axioms Erdos1052.W36.sum_unitaryDivisors_eq_sum_proper_add_self
#print axioms Erdos1052.W36.isUnitaryPerfect_iff_sum_unitaryDivisors
