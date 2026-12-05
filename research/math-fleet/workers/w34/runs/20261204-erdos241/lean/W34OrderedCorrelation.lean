import W34OrderedPairSums

/-!
# Total orientation imbalance over triples in a B₃ set

Each ordered triple of distinct elements contributes one fewer reverse start
than the cardinality of the original set. This counts the total contribution
without any limiting or Fourier assumptions.
-/

open W34Signed W34OrderedPairSums
open scoped BigOperators

namespace W34OrderedCorrelation

/-- Difference between the numbers of forward and reverse starts, taken as
a natural number for an ordered triple of distinct elements of A. -/
def contribution (A : Finset ℕ) (a b c : ℕ) : ℕ :=
  (starts A ((b : ℤ) - a) ((c : ℤ) - b)).card -
    (starts A ((c : ℤ) - b) ((b : ℤ) - a)).card

/-- Sum over all rooted, ordered triples with no repeated vertex. -/
def total (A : Finset ℕ) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ A.erase a, ∑ c ∈ (A.erase a).erase b, contribution A a b c

private theorem last_sum {A : Finset ℕ} (hA : IsB3 A) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A.erase a) :
    (∑ c ∈ (A.erase a).erase b, contribution A a b c) = (A.card - 2) * (A.card - 1) := by
  have hs : ((A.erase a).erase b).card = A.card - 2 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    omega
  calc
    _ = ∑ _c ∈ (A.erase a).erase b, (A.card - 1) := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨hcb, hca'⟩ := Finset.mem_erase.mp hc
      obtain ⟨hca, hcA⟩ := Finset.mem_erase.mp hca'
      obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
      obtain ⟨hf, hr⟩ := ordered_counts hA ha hbA hcA hba.symm hcb.symm hca.symm
      simp only [contribution, hf, hr]
    _ = (A.card - 2) * (A.card - 1) := by
      simp [Finset.sum_const, nsmul_eq_mul, hs]

theorem total_eq {A : Finset ℕ} (hA : IsB3 A) :
    total A = A.card * (A.card - 1) ^ 2 * (A.card - 2) := by
  unfold total
  calc
    _ = ∑ _a ∈ A, (A.card - 1) * ((A.card - 2) * (A.card - 1)) := by
      apply Finset.sum_congr rfl
      intro a ha
      calc
        _ = ∑ _b ∈ A.erase a, (A.card - 2) * (A.card - 1) := by
          apply Finset.sum_congr rfl
          intro b hb
          exact last_sum hA ha hb
        _ = (A.card - 1) * ((A.card - 2) * (A.card - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha]
    _ = A.card * (A.card - 1) ^ 2 * (A.card - 2) := by
      simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_comm, mul_left_comm, mul_assoc]

end W34OrderedCorrelation
