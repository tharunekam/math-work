import BlockExtension

/-! Iteration of a sparse squarefree lower sieve, including its density and pointwise estimates. -/

namespace Fleet687.Bonferroni

open Finset

structure SieveState (ι : Type*) where
  carrier : Finset ι
  core : Finset (Finset ι)
  extra : Finset (Finset ι)

/-- All monomials lie in the previously processed primes, and the two classes are disjoint. -/
def SieveState.Valid {ι : Type*} (s : SieveState ι) : Prop :=
  (∀ T ∈ s.core, T ⊆ s.carrier) ∧ (∀ T ∈ s.extra, T ⊆ s.carrier) ∧ Disjoint s.core s.extra

/-- Start with the exact Euler factor at one prime. -/
def SieveState.seed {ι : Type*} (p : ι) : SieveState ι :=
  ⟨{p}, ({p} : Finset ι).powerset, ∅⟩

/-- Append one disjoint block, retaining at most one extra rank over the whole sieve. -/
def SieveState.next {ι : Type*} [DecidableEq ι] (s : SieveState ι) (Q : Finset ι) (k : ℕ) :
    SieveState ι :=
  let A := Q.powerset.filter (fun T => T.card ≤ 2*k)
  let B := Q.powersetCard (2*k+1)
  ⟨s.carrier ∪ Q, joinFamilies s.core A, joinFamilies s.extra A ∪ joinFamilies s.core B⟩

theorem sieve_seed_valid {ι : Type*} (p : ι) : (SieveState.seed p).Valid := by
  refine ⟨fun _ ht => mem_powerset.mp ht, ?_, ?_⟩
  · simp [SieveState.seed]
  · simp [SieveState.seed]

/-- No duplicates enter at an iteration, including between the full and correction families. -/
theorem sieve_next_valid {ι : Type*} [DecidableEq ι] (s : SieveState ι) (Q : Finset ι)
    (k : ℕ) (prior : s.Valid) (sep : Disjoint s.carrier Q) : (s.next Q k).Valid := by
  let A := Q.powerset.filter (fun T => T.card ≤ 2*k)
  let B := Q.powersetCard (2*k+1)
  have good : ∀ T ∈ A, T ⊆ Q := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have edge : ∀ T ∈ B, T ⊆ Q := fun _ h => (mem_powersetCard.mp h).1
  rcases prior with ⟨core, extra, different⟩
  refine ⟨fun _ h => ((mem_joinFamilies_iff sep core good).mp h).1, ?_, ?_⟩
  · intro T h
    rcases mem_union.mp h with lo | hi
    · exact ((mem_joinFamilies_iff sep extra good).mp lo).1
    · exact ((mem_joinFamilies_iff sep core edge).mp hi).1
  · apply Finset.disjoint_left.mpr
    intro T hCore hExtra
    have row := (mem_joinFamilies_iff sep core good).mp hCore
    rcases mem_union.mp hExtra with lo | hi
    · exact Finset.disjoint_left.mp different row.2.1 ((mem_joinFamilies_iff sep extra good).mp lo).2.1
    · have bound := (mem_filter.mp row.2.2).2
      have rank := (mem_powersetCard.mp ((mem_joinFamilies_iff sep core edge).mp hi).2.2).2
      omega

/-- Track a pointwise lower and upper bound when adding one block. The formula
also applies at hit rows where an upper factor vanishes. -/
theorem sieve_step_sandwich (C E q u l b : ℝ)
    (core : q ≤ C) (lower : C+E ≤ q) (nonneg : 0 ≤ q)
    (unit : 0 ≤ u) (lo : l ≤ b) (up : b ≤ u) :
    C*u+(E*u-C*(u-l)) ≤ q*b ∧ q*b ≤ C*u := by
  have m := mul_le_mul_of_nonneg_right lower unit
  have charge : 0 ≤ u-l := by linarith
  have lost := mul_le_mul_of_nonneg_right core charge
  have block := mul_le_mul_of_nonneg_left lo nonneg
  have right :=
    (mul_le_mul_of_nonneg_left up nonneg).trans (mul_le_mul_of_nonneg_right core unit)
  constructor
  · linarith only [m, lost, block]
  · exact right

/-- For a model with positive upper factors, the relative loss adds exactly.
The old core may vanish. No division by that core enters the identity. -/
theorem sieve_step_relative (C E u e lost : ℝ) (positive : 0 < u)
    (model : C+E = C*(1-lost)) :
    C*u+(E*u-C*e) = (C*u)*(1-(lost+e/u)) := by
  have exactE : E = -C*lost := by linarith only [model]
  rw [exactE]
  field_simp [positive.ne']
  ring

/-- Evaluation of the seed and of one squarefree sieve iteration. -/
theorem sieve_seed_evaluation {ι : Type*} (p : ι) (v : ι → ℝ) :
    familySum (SieveState.seed p).core v = 1-v p ∧
    familySum (SieveState.seed p).extra v = 0 := by
  classical
  constructor
  · exact (Finset.prod_one_add (f := fun i => -v i) ({p} : Finset ι)).symm.trans
      (by simp [sub_eq_add_neg])
  · simp [familySum, SieveState.seed]

theorem sieve_next_evaluation {ι : Type*} [DecidableEq ι] (s : SieveState ι)
    (Q : Finset ι) (k : ℕ) (v : ι → ℝ) (valid : s.Valid) (sep : Disjoint s.carrier Q) :
    familySum (s.next Q k).core v = familySum s.core v * blockTrunc Q v (2*k) ∧
    familySum (s.next Q k).extra v = familySum s.extra v * blockTrunc Q v (2*k) -
      familySum s.core v * (blockTrunc Q v (2*k) - blockTrunc Q v (2*k+1)) := by
  rw [block_trunc_gap]
  exact extend_block_family s.core s.extra s.carrier Q sep valid.1 valid.2.1 v k

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sieve_seed_valid
#print axioms Fleet687.Bonferroni.sieve_next_valid
#print axioms Fleet687.Bonferroni.sieve_step_sandwich
#print axioms Fleet687.Bonferroni.sieve_step_relative
#print axioms Fleet687.Bonferroni.sieve_seed_evaluation
#print axioms Fleet687.Bonferroni.sieve_next_evaluation
