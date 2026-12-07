module
prelude
public import LastCountThreshold
public import FormalConjectures.ErdosProblems.«41»
public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

@[expose] public section
namespace Erdos41.LastCountThreshold
open Filter Set

/-- One less than the (i+1)st positive element of A. An occurrence of
zero in A is deliberately skipped, as in the official Icc 1 N count. -/
noncomputable def lastPositive (A : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (fun k : ℕ => k+1∈A) i

private theorem shifted_infinite (A : Set ℕ) (inf : A.Infinite) :
    (Set.ofPred (fun k : ℕ => k+1∈A)).Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro k
  obtain ⟨b,member,large⟩ := inf.exists_gt (k+1)
  refine ⟨b-1,?_,by omega⟩
  change b-1+1∈A
  simpa only [show b-1+1=b by omega] using member

private theorem positive_count (A : Set ℕ) (N : ℕ)
    [DecidablePred (fun k : ℕ => k+1∈A)] :
    (A∩Icc 1 N).ncard=Nat.count (fun k : ℕ => k+1∈A) N := by
  let s := (Finset.range N).filter (fun k : ℕ => k+1∈A)
  have sets : A∩Icc 1 N=Nat.succ '' (s : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨ax,lo,hi⟩
      cases x with
      | zero => omega
      | succ y =>
        refine ⟨y,?_,rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ax⟩
    · rintro ⟨y,ys,rfl⟩
      obtain ⟨bound,member⟩ := Finset.mem_filter.mp ys
      exact ⟨member,by omega,by have lo := Finset.mem_range.mp bound; omega⟩
  rw [sets,Set.ncard_image_of_injective _ Nat.succ_injective,Set.ncard_coe_finset]
  exact (Nat.count_eq_card_filter_range _ _).symm

theorem original_inverse (A : Set ℕ) (inf : A.Infinite) :
    Inverse (fun N => (A∩Icc 1 N).ncard) (lastPositive A) := by
  classical
  have shifted := shifted_infinite A inf
  constructor
  · intro x y le
    simp only [positive_count]
    exact Nat.count_monotone _ le
  · intro i
    rw [positive_count]
    exact Nat.count_nth_of_infinite shifted i
  · intro x
    rw [positive_count]
    exact Nat.le_nth_count shifted x

/-- A finite physical window accepts exactly the clamped one-rank tests.
The equivalence holds even when A has a site at zero. -/
theorem original_window (A : Set ℕ) (inf : A.Infinite) (p q L U : ℕ) :
    (∃N, L≤N ∧ N≤U ∧ p*(A∩Icc 1 N).ncard^3<q*N) ↔
    (∃i, L≤min U (lastPositive A i) ∧ p*i^3<q*min U (lastPositive A i)) :=
  window_iff (original_inverse A inf) (fun i N => p*i^3<q*N)
    (fun _ _ _ h t => t.trans_le (Nat.mul_le_mul_left q h))
    (fun _ _ _ h t => (Nat.mul_le_mul_left p (Nat.pow_le_pow_left h 3)).trans_lt t) L U

/-- Adjoining all sites beyond U gives the same exact finite-window
test even for a finite or empty set. No B₃ assumption is required. -/
theorem original_window_all (A : Set ℕ) (p q L U : ℕ) :
    (∃N, L≤N ∧ N≤U ∧ p*(A∩Icc 1 N).ncard^3<q*N) ↔
    (∃i, L≤min U (lastPositive (A∪Ioi U) i) ∧
      p*i^3<q*min U (lastPositive (A∪Ioi U) i)) := by
  have infinite : (A∪Ioi U).Infinite := by
    apply Set.infinite_iff_exists_gt.mpr
    intro k
    refine ⟨max k U+1,Or.inr ?_,?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
    · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have same (N : ℕ) (le : N≤U) : A∩Icc 1 N=(A∪Ioi U)∩Icc 1 N := by
    ext x
    constructor
    · rintro ⟨ax,h⟩
      exact ⟨Or.inl ax,h⟩
    · rintro ⟨ax | beyond,h⟩
      · exact ⟨ax,h⟩
      · have hi := h.2
        change U<x at beyond
        omega
  rw [← original_window (A∪Ioi U) infinite p q L U]
  constructor <;> rintro ⟨N,lo,hi,test⟩ <;> refine ⟨N,lo,hi,?_⟩
  · simpa only [← same N hi] using test
  · simpa only [same N hi] using test

/-- The exact real liminf in the original problem is the real liminf
on the last physical position before each successive positive site. -/
theorem original_liminf (A : Set ℕ) (inf : A.Infinite) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) =
      atTop.liminf (fun i : ℕ => (i:ℝ)/(lastPositive A i:ℝ)^(1/3:ℝ)) := by
  rw [Filter.liminf_eq,Filter.liminf_eq]
  apply congrArg sSup
  ext z
  change (∀ᶠ N : ℕ in atTop, z ≤ ((A∩Icc 1 N).ncard:ℝ)/(N:ℝ)^(1/3:ℝ)) ↔
    (∀ᶠ i : ℕ in atTop, z ≤ (i:ℝ)/(lastPositive A i:ℝ)^(1/3:ℝ))
  rw [Filter.eventually_atTop,Filter.eventually_atTop]
  apply eventual_iff (original_inverse A inf) (fun i n => z≤(i:ℝ)/(n:ℝ)^(1/3:ℝ))
  intro i x y pos order h
  have denom : (x:ℝ)^(1/3:ℝ)≤(y:ℝ)^(1/3:ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast order) (by norm_num)
  exact h.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Real.rpow_pos_of_pos (by exact_mod_cast pos) _) denom)

theorem root_iff_last_positive :
    (type_of% @Erdos41.erdos_41) ↔ ∀A : Set ℕ, NtupleCondition A 3 → A.Infinite →
      atTop.liminf (fun i : ℕ => (i:ℝ)/(lastPositive A i:ℝ)^(1/3:ℝ))=0 := by
  constructor
  · intro root A B inf
    rw [← original_liminf A inf]
    exact root A B inf
  · intro last A B inf
    rw [original_liminf A inf]
    exact last A B inf

end Erdos41.LastCountThreshold
#print axioms Erdos41.LastCountThreshold.original_inverse
#print axioms Erdos41.LastCountThreshold.original_window
#print axioms Erdos41.LastCountThreshold.original_window_all
#print axioms Erdos41.LastCountThreshold.original_liminf
#print axioms Erdos41.LastCountThreshold.root_iff_last_positive
