import Mathlib
import DyadicDecoder

namespace AdjacentMoments
open Finset
open scoped BigOperators

def row (P : Finset ℕ) (b : ℕ) : ℕ :=
  ∑ I ∈ P.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

/-- Insertion recurrence, also formalized in the A359795 cardinality reduction by jknollm. -/
theorem row_insert {P : Finset ℕ} {a : ℕ} (ha : a ∉ P) (b : ℕ) :
    row (insert a P) b = insertWeight (row P) (a+1) b := by
  unfold row insertWeight
  rw [Finset.sum_powerset_insert ha]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hi : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
  rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
    Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
  ring

/-- Extending an ordinary prefix by any disjoint finite set gives a represented completion. -/
theorem extends_row_union (n : ℕ) (P T : Finset ℕ) (k : ℕ)
    (hd : Disjoint P T) (hr : ∀ j ∈ T, k ≤ j ∧ j < k+n) :
    Extends (row P) (k+1) (row (P ∪ T) 1) := by
  induction n generalizing P T k with
  | zero =>
    have ht : T=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have := hr j hj
      omega
    simpa [ht] using Extends.done (row P) (k+1)
  | succ n ih =>
    by_cases hk : k ∈ T
    · have hp : k ∉ P := fun h => Finset.disjoint_left.mp hd h hk
      have hsmall : Disjoint (insert k P) (T.erase k) := by
        apply Finset.disjoint_left.mpr
        intro j hj ht
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact (Finset.mem_erase.mp ht).1 rfl
        · exact Finset.disjoint_left.mp hd h (Finset.mem_erase.mp ht).2
      have hr' : ∀ j ∈ T.erase k, k+1 ≤ j ∧ j < k+1+n := by
        intro j hj
        obtain ⟨hne, hT⟩ := Finset.mem_erase.mp hj
        have := hr j hT
        omega
      have eqsets : insert k P ∪ T.erase k = P ∪ T := by
        ext j
        by_cases e : j = k
        · subst j
          simp [hk]
        · simp [e]
      have eqstate : row (insert k P) = insertWeight (row P) (k+1) :=
        funext (row_insert hp)
      have restProof := ih (insert k P) (T.erase k) (k+1) hsmall hr'
      rw [eqsets, eqstate] at restProof
      exact Extends.take restProof
    · have hr' : ∀ j ∈ T, k+1 ≤ j ∧ j < k+1+n := by
        intro j hj
        have := hr j hj
        have : j ≠ k := fun e => hk (e ▸ hj)
        omega
      exact Extends.skip (ih P T (k+1) hd hr')

theorem extends_row (S : Finset ℕ) : Extends (fun _ => 1) 1 (row S 1) := by
  have he : row ∅ = fun _ => 1 := by funext b; simp [row]
  have h := extends_row_union (S.sup id+1) ∅ S 0 (by simp) (by
    intro j hj
    have hj' : j ≤ S.sup id := Finset.le_sup (f := id) hj
    omega)
  simpa only [he, Finset.empty_union, Nat.zero_add] using h

/-- A verified finite rejection excludes every ordinary support of the original inequality. -/
theorem no_row_of_rejection (T : Finset ℕ) (fuel : ℕ)
    (hr : possible fuel (fun _ => 1) 1 (row T 3) = false) (S : Finset ℕ) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠ row T 3 := by
  intro he
  have hvalue : row S 1 = row T 3 := by simpa only [row, Nat.one_ascFactorial] using he
  exact rejected_no_extension fuel _ _ _ hr (hvalue ▸ extends_row S)

/-- Fully unrestricted ordinary support for the concrete consecutive triple. -/
theorem no_row_three_initial (S : Finset ℕ) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠ row {0,1,2} 3 := by
  apply no_row_of_rejection _ 23
  have hy : row {0,1,2} 3 = 4555 := by decide
  rw [hy]
  decide

#print axioms no_row_of_rejection
#print axioms no_row_three_initial
end AdjacentMoments
