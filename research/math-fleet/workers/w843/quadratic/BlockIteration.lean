import BlockState

/-! Evaluation of a finite sequence of disjoint block-sieve steps. -/

namespace Fleet687.Bonferroni

open Finset

/-- Start at an exact prime and successively append the given disjoint blocks. -/
def accumulated {ι : Type*} [DecidableEq ι] (p : ι) (Q : ℕ → Finset ι) (k : ℕ → ℕ) :
    ℕ → SieveState ι
  | 0 => SieveState.seed p
  | n+1 => (accumulated p Q k n).next (Q n) (k n)

theorem accumulated_valid {ι : Type*} [DecidableEq ι] (p : ι) (Q : ℕ → Finset ι) (k : ℕ → ℕ)
    (n : ℕ) (separate : ∀ j < n, Disjoint (accumulated p Q k j).carrier (Q j)) :
    (accumulated p Q k n).Valid := by
  induction n with
  | zero => exact sieve_seed_valid p
  | succ n ih =>
    exact sieve_next_valid _ _ _ (ih (fun j hj => separate j (by omega))) (separate n (by omega))

/-- The lower polynomial and its even core enclose the ordinary product for
every independent-weight model and every Boolean incidence vector. -/
theorem accumulated_sandwich {ι : Type*} [DecidableEq ι] (p : ι) (Q : ℕ → Finset ι) (k : ℕ → ℕ)
    (v : ι → ℝ) (bounds : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (n : ℕ)
    (separate : ∀ j < n, Disjoint (accumulated p Q k j).carrier (Q j)) :
    let s := accumulated p Q k n
    familySum s.core v + familySum s.extra v ≤ ∏ i ∈ s.carrier, (1-v i) ∧
    (∏ i ∈ s.carrier, (1-v i)) ≤ familySum s.core v := by
  induction n with
  | zero =>
    have seed := sieve_seed_evaluation p v
    change familySum (SieveState.seed p).core v + familySum (SieveState.seed p).extra v ≤
        (∏ i ∈ ({p} : Finset ι), (1-v i)) ∧
      (∏ i ∈ ({p} : Finset ι), (1-v i)) ≤ familySum (SieveState.seed p).core v
    rw [seed.1, seed.2, prod_singleton, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    let s := accumulated p Q k n
    have prior := fun (j : ℕ) (hj : j < n) => separate j (by omega)
    have sep := separate n (by omega)
    have valid := accumulated_valid p Q k n prior
    have rows := ih prior
    have before : 0 ≤ ∏ i ∈ s.carrier, (1-v i) := prod_nonneg fun i _ => sub_nonneg.mpr (bounds i).2
    have fresh : 0 ≤ ∏ i ∈ Q n, (1-v i) := prod_nonneg fun i _ => sub_nonneg.mpr (bounds i).2
    have cut := block_trunc_envelopes (Q n) v (fun i _ => bounds i) (k n)
    have evals := sieve_next_evaluation s (Q n) (k n) v valid sep
    change familySum (s.next (Q n) (k n)).core v + familySum (s.next (Q n) (k n)).extra v ≤
        (∏ i ∈ s.carrier ∪ Q n, (1-v i)) ∧
      (∏ i ∈ s.carrier ∪ Q n, (1-v i)) ≤ familySum (s.next (Q n) (k n)).core v
    rw [evals.1, evals.2, prod_union sep]
    exact sieve_step_sandwich _ _ _ _ _ _ rows.2 rows.1 before (fresh.trans cut.2) cut.1 cut.2

/-- The total relative loss of the signed family is the sum of the omitted
single-block ranks divided by their positive even factors. -/
theorem accumulated_relative {ι : Type*} [DecidableEq ι] (p : ι) (Q : ℕ → Finset ι) (k : ℕ → ℕ)
    (v : ι → ℝ) (n : ℕ) (separate : ∀ j < n, Disjoint (accumulated p Q k j).carrier (Q j))
    (positive : ∀ j < n, 0 < blockTrunc (Q j) v (2*k j)) :
    let s := accumulated p Q k n
    let u (j : ℕ) := blockTrunc (Q j) v (2*k j)
    let l (j : ℕ) := blockTrunc (Q j) v (2*k j+1)
    familySum s.core v + familySum s.extra v =
      familySum s.core v * (1-∑ j ∈ range n, (u j-l j)/u j) := by
  induction n with
  | zero =>
    have seed := sieve_seed_evaluation p v
    simp only [accumulated, seed.2, add_zero, range_zero, sum_empty, sub_zero, mul_one]
  | succ n ih =>
    let s := accumulated p Q k n
    let u (j : ℕ) := blockTrunc (Q j) v (2*k j)
    let l (j : ℕ) := blockTrunc (Q j) v (2*k j+1)
    have prior := fun (j : ℕ) (hj : j < n) => separate j (by omega)
    have valid := accumulated_valid p Q k n prior
    have eq := ih prior (fun j hj => positive j (by omega))
    have evals := sieve_next_evaluation s (Q n) (k n) v valid (separate n (by omega))
    change familySum (s.next (Q n) (k n)).core v + familySum (s.next (Q n) (k n)).extra v =
      familySum (s.next (Q n) (k n)).core v * (1-∑ j ∈ range (n+1), (u j-l j)/u j)
    rw [evals.1, evals.2, sum_range_succ]
    exact sieve_step_relative _ _ (u n) (u n-l n) _ (positive n (by omega)) eq

/-- A uniform relative-error budget retains the indicated fraction of the original density. -/
theorem accumulated_fraction {ι : Type*} [DecidableEq ι] (p : ι) (Q : ℕ → Finset ι) (k : ℕ → ℕ)
    (v : ι → ℝ) (bounds : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (n : ℕ)
    (separate : ∀ j < n, Disjoint (accumulated p Q k j).carrier (Q j))
    (positive : ∀ j < n, 0 < blockTrunc (Q j) v (2*k j))
    (keep : ℝ) (hk : 0 ≤ keep) (budget : ∑ j ∈ range n, (blockTrunc (Q j) v (2*k j) - blockTrunc (Q j) v (2*k j+1)) /
        blockTrunc (Q j) v (2*k j) ≤ 1-keep) :
    let s := accumulated p Q k n
    keep * (∏ i ∈ s.carrier, (1-v i)) ≤ familySum (s.core ∪ s.extra) v := by
  let s := accumulated p Q k n
  have good := accumulated_valid p Q k n separate
  have split : familySum (s.core ∪ s.extra) v = familySum s.core v + familySum s.extra v :=
    Finset.sum_union good.2.2
  have eq := accumulated_relative p Q k v n separate positive
  have upper := (accumulated_sandwich p Q k v bounds n separate).2
  have nonneg : 0 ≤ familySum s.core v := (prod_nonneg fun i (_ : i ∈ s.carrier) =>
    sub_nonneg.mpr (bounds i).2).trans upper
  change _ ≤ familySum (s.core ∪ s.extra) v
  rw [split, eq]
  calc
    _ ≤ keep * familySum s.core v := mul_le_mul_of_nonneg_left upper hk
    _ = familySum s.core v * keep := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [budget]) nonneg

/-- A half-unit budget for relative block errors retains at least half the full
survival density. The combined family consists of distinct squarefree sets. -/
theorem accumulated_half {ι : Type*} [DecidableEq ι] (p : ι) (Q : ℕ → Finset ι) (k : ℕ → ℕ)
    (v : ι → ℝ) (bounds : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (n : ℕ)
    (separate : ∀ j < n, Disjoint (accumulated p Q k j).carrier (Q j))
    (positive : ∀ j < n, 0 < blockTrunc (Q j) v (2*k j))
    (budget : ∑ j ∈ range n, (blockTrunc (Q j) v (2*k j) - blockTrunc (Q j) v (2*k j+1)) /
        blockTrunc (Q j) v (2*k j) ≤ 1/2) :
    let s := accumulated p Q k n
    (1/2) * (∏ i ∈ s.carrier, (1-v i)) ≤ familySum (s.core ∪ s.extra) v := by
  exact accumulated_fraction p Q k v bounds n separate positive (1/2) (by norm_num)
    (by simpa only [show (1 : ℝ)-(1/2)=1/2 by norm_num] using budget)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.accumulated_valid
#print axioms Fleet687.Bonferroni.accumulated_sandwich
#print axioms Fleet687.Bonferroni.accumulated_relative
#print axioms Fleet687.Bonferroni.accumulated_fraction
#print axioms Fleet687.Bonferroni.accumulated_half
