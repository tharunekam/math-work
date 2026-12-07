import Mathlib.LinearAlgebra.Matrix.Rank

namespace CycleForcing

open Finset
open scoped BigOperators

variable {ι F : Type*} [LinearOrder ι] [Field F]

/-- The vertices are in discovery order. Entries at seed coordinates are known
from the start. Every other coordinate has a trusted earlier row as a pivot. -/
def OrderedPivots (M : Matrix ι ι F) (seed : ι → Prop) : Prop :=
  ∀ j, ¬ seed j → ∃ i, i < j ∧ M i j = 1 ∧
    ∀ k, j < k → ¬ seed k → M i k = 0

/-- An unordered error admits independent modifications in both orientations.
Preseeding its later endpoint preserves every pivot still needed. -/
theorem add_error (M N : Matrix ι ι F) (seed : ι → Prop) (x y : ι)
    (hxy : x < y) (cert : OrderedPivots M seed)
    (same : ∀ i k, ¬ ((i = x ∧ k = y) ∨ (i = y ∧ k = x)) → N i k = M i k) :
    OrderedPivots N (fun k => seed k ∨ k = y) := by
  intro j hj
  obtain ⟨i, hij, hp, hzero⟩ := cert j (fun h => hj (Or.inl h))
  have keep (k : ι) (hjk : j ≤ k) (hky : k ≠ y) : N i k = M i k := by
    apply same
    rintro (⟨_, hk⟩ | ⟨hi, hk⟩)
    · exact hky hk
    · rw [hi] at hij
      rw [hk] at hjk
      exact (lt_irrefl j) (lt_of_le_of_lt hjk (lt_trans hxy hij))
  refine ⟨i, hij, (keep j le_rfl (fun h => hj (Or.inr h))).trans hp, ?_⟩
  intro k hjk hk
  exact (keep k hjk.le (fun h => hk (Or.inr h))).trans
    (hzero k hjk (fun h => hk (Or.inl h)))

variable [Fintype ι] [WellFoundedLT ι]

/-- A homogeneous vector zero on the seeds is zero on every coordinate. -/
theorem kernel_zero (M : Matrix ι ι F) (seed : ι → Prop)
    (cert : OrderedPivots M seed) (v : ι → F)
    (rows : ∀ i, ∑ k, M i k * v k = 0) (hz : ∀ k, seed k → v k = 0) :
    ∀ j, v j = 0 := by
  classical
  intro j
  refine wellFounded_lt.induction j ?_
  intro j ih
  by_cases hseed : seed j
  · exact hz j hseed
  obtain ⟨i, _, hp, hzero⟩ := cert j hseed
  have single : ∑ k, M i k * v k = M i j * v j := by
    apply Finset.sum_eq_single j
    · intro k _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [ih k hlt]
      · by_cases hs : seed k
        · simp [hz k hs]
        · simp [hzero k hgt hs]
    · simp
  calc
    v j = M i j * v j := by rw [hp, one_mul]
    _ = ∑ k, M i k * v k := single.symm
    _ = 0 := rows i

/-- Restricting solutions of the homogeneous equations to the seeds is injective. -/
theorem seed_restriction_injective (M : Matrix ι ι F) (seed : ι → Prop)
    (cert : OrderedPivots M seed) :
    Function.Injective (fun v : {v : ι → F // ∀ i, ∑ k, M i k * v k = 0} =>
      fun k : {i : ι // seed i} => v.val k.val) := by
  intro v w h
  have rows (i : ι) : ∑ k, M i k * (v.val k - w.val k) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, v.property i, w.property i, sub_self]
  have seeds (k : ι) (hk : seed k) : v.val k - w.val k = 0 :=
    sub_eq_zero.mpr (congrFun h ⟨k, hk⟩)
  apply Subtype.ext
  funext j
  exact sub_eq_zero.mp (kernel_zero M seed cert _ rows seeds j)

/-- The number of seeds bounds nullity over an arbitrary field, hence supplies
a numerical lower bound on matrix rank. -/
theorem rank_add_seeds (M : Matrix ι ι F) (seed : ι → Prop) [DecidablePred seed]
    (cert : OrderedPivots M seed) :
    Fintype.card ι ≤ M.rank + Fintype.card {i : ι // seed i} := by
  classical
  let restrict : LinearMap.ker M.mulVecLin →ₗ[F] ({i : ι // seed i} → F) :=
    { toFun := fun v k => v.val k.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have rows (v : LinearMap.ker M.mulVecLin) (i : ι) :
      ∑ k, M i k * v.val k = 0 := by
    have h : M.mulVecLin v.val = 0 := v.property
    exact congrFun h i
  have inj : Function.Injective restrict := by
    intro v w h
    apply Subtype.ext
    let v' : {v : ι → F // ∀ i, ∑ k, M i k * v k = 0} := ⟨v.val, rows v⟩
    let w' : {v : ι → F // ∀ i, ∑ k, M i k * v k = 0} := ⟨w.val, rows w⟩
    have eq : v' = w' := seed_restriction_injective M seed cert
      (show (fun k : {i : ι // seed i} => v'.val k.val) =
        (fun k : {i : ι // seed i} => w'.val k.val) from h)
    exact congrArg Subtype.val eq
  have bound : Module.finrank F (LinearMap.ker M.mulVecLin) ≤
      Fintype.card {i : ι // seed i} := by
    calc
      _ = Module.finrank F (LinearMap.range restrict) :=
        (LinearMap.finrank_range_of_inj inj).symm
      _ ≤ Module.finrank F ({i : ι // seed i} → F) := Submodule.finrank_le _
      _ = _ := Module.finrank_pi F
  have equality := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at equality
  change Fintype.card ι ≤
    Module.finrank F (LinearMap.range M.mulVecLin) + Fintype.card {i : ι // seed i}
  rw [← equality]
  exact Nat.add_le_add_left bound _


/-- Every changed upper column costs at most one new seed. Entries below that
diagonal in discovery order are unrestricted. -/
theorem mark_upper_columns (M N : Matrix ι ι F) (seed : ι → Prop)
    (bad : ι → ι → Prop) (cert : OrderedPivots M seed)
    (agree : ∀ i k, i < k → ¬ bad i k → N i k = M i k) :
    OrderedPivots N (fun k => seed k ∨ ∃ i, i < k ∧ bad i k) := by
  intro j hj
  obtain ⟨i, hij, hp, hz⟩ := cert j (fun h => hj (Or.inl h))
  have keep (k : ι) (hik : i < k) (hk : ¬ ∃ u, u < k ∧ bad u k) :
      N i k = M i k :=
    agree i k hik (fun h => hk ⟨i, hik, h⟩)
  refine ⟨i, hij, (keep j hij (fun h => hj (Or.inr h))).trans hp, ?_⟩
  intro k hjk hk
  exact (keep k (lt_trans hij hjk) (fun h => hk (Or.inr h))).trans
    (hz k hjk (fun h => hk (Or.inl h)))

theorem rank_with_upper_changes (M N : Matrix ι ι F) (seed : ι → Prop)
    (bad : ι → ι → Prop) (cert : OrderedPivots M seed)
    (agree : ∀ i k, i < k → ¬ bad i k → N i k = M i k) :
    Fintype.card ι ≤ N.rank + Nat.card {k : ι // seed k ∨ ∃ i, i < k ∧ bad i k} := by
  classical
  simpa only [Nat.card_eq_fintype_card] using
    rank_add_seeds N _ (mark_upper_columns M N seed bad cert agree)

end CycleForcing

#print axioms CycleForcing.add_error
#print axioms CycleForcing.kernel_zero
#print axioms CycleForcing.seed_restriction_injective
#print axioms CycleForcing.rank_add_seeds
#print axioms CycleForcing.mark_upper_columns
#print axioms CycleForcing.rank_with_upper_changes
