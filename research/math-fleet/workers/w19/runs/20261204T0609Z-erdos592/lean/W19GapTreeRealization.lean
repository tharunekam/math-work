import W19HeightConstraints
import W19GapTree

/-!
Exact finite ordered-partition realization of interval-height constraints.

A gap `a : Fin n` lies immediately before leaf `a + 1`. Consequently the
gaps between leaves `left i` and `right i` have indices `left i ≤ a < right i`;
their right endpoints lie in `(left i, right i]`. Positive prescribed heights
are realized exactly when the checked eligible-gap criterion holds. With a
common upper bound `K`, the realization has positive gaps bounded by `K`,
singleton blocks at level zero, and one block at level `K`.

This theorem concerns a fixed family of finite intervals. It does not choose
a legal game chronology, construct adaptive headers, or synchronize strategies.
-/

namespace W19GapTreeRealization

open W19GapTree

universe u

variable {I : Type u} {n : ℕ}

/-- Each specified pair of leaves first belongs to a common block at its
prescribed height. -/
def MergeProfile (left right : I → Fin (n + 1)) (height : I → ℕ)
    (g : Fin n → ℕ) : Prop :=
  ∀ i h, levelCode g h (left i) = levelCode g h (right i) ↔ height i ≤ h

theorem mergeProfile_iff_intervalMax (left right : I → Fin (n + 1))
    (height : I → ℕ) (horder : ∀ i, left i ≤ right i) (g : Fin n → ℕ) :
    MergeProfile left right height g ↔
      ∀ i, intervalMax g (left i) (right i) = height i := by
  constructor
  · intro h i
    apply le_antisymm
    · exact (levelCode_eq_iff_intervalMax g (height i) (horder i)).mp
        ((h i (height i)).mpr le_rfl)
    · exact (h i (intervalMax g (left i) (right i))).mp
        ((levelCode_eq_iff_intervalMax g _ (horder i)).mpr le_rfl)
  · intro h i k
    rw [levelCode_eq_iff_intervalMax g k (horder i), h i]

/-- The general finite-set criterion specializes exactly to leaf intervals. -/
theorem intervalMax_realization_iff_criterion
    (left right : I → Fin (n + 1)) (height : I → ℕ)
    (hpos : ∀ i, 0 < height i) :
    (∃ g : Fin n → ℕ, ∀ i, intervalMax g (left i) (right i) = height i) ↔
      W19HeightConstraints.Criterion (fun i => gapInterval (left i) (right i)) height := by
  exact W19HeightConstraints.sup_realization_iff
    (fun i => gapInterval (left i) (right i)) height hpos

/-- A height certificate is equivalent to actual nested-partition merge data
on the fixed ordered leaves. -/
theorem mergeProfile_realization_iff_criterion
    (left right : I → Fin (n + 1)) (height : I → ℕ)
    (horder : ∀ i, left i ≤ right i) (hpos : ∀ i, 0 < height i) :
    (∃ g : Fin n → ℕ, MergeProfile left right height g) ↔
      W19HeightConstraints.Criterion (fun i => gapInterval (left i) (right i)) height := by
  constructor
  · rintro ⟨g, hg⟩
    exact (intervalMax_realization_iff_criterion left right height hpos).mp
      ⟨g, (mergeProfile_iff_intervalMax left right height horder g).mp hg⟩
  · intro h
    obtain ⟨g, hg⟩ :=
      (intervalMax_realization_iff_criterion left right height hpos).mpr h
    exact ⟨g, (mergeProfile_iff_intervalMax left right height horder g).mpr hg⟩

/-- Positive bounded prescribed heights have a realization with every gap
positive and bounded, including gaps outside every prescribed interval. -/
theorem positive_bounded_mergeProfile
    (left right : I → Fin (n + 1)) (height : I → ℕ) (K : ℕ)
    (horder : ∀ i, left i ≤ right i) (hK : 0 < K)
    (hpos : ∀ i, 0 < height i) (hbound : ∀ i, height i ≤ K)
    (h : W19HeightConstraints.Criterion
      (fun i => gapInterval (left i) (right i)) height) :
    ∃ g : Fin n → ℕ, (∀ a, 1 ≤ g a ∧ g a ≤ K) ∧ MergeProfile left right height g := by
  obtain ⟨g, hg, hmax⟩ := W19HeightConstraints.positive_bounded_realization
    (fun i => gapInterval (left i) (right i)) height K hK hpos hbound h
  refine ⟨g, fun a => ⟨Nat.succ_le_of_lt (hg a).1, (hg a).2⟩, ?_⟩
  exact (mergeProfile_iff_intervalMax left right height horder g).mpr hmax

theorem bounded_mergeProfile_iff_criterion
    (left right : I → Fin (n + 1)) (height : I → ℕ) (K : ℕ)
    (horder : ∀ i, left i ≤ right i) (hK : 0 < K)
    (hpos : ∀ i, 0 < height i) (hbound : ∀ i, height i ≤ K) :
    (∃ g : Fin n → ℕ, (∀ a, 1 ≤ g a ∧ g a ≤ K) ∧ MergeProfile left right height g) ↔
      W19HeightConstraints.Criterion (fun i => gapInterval (left i) (right i)) height := by
  constructor
  · rintro ⟨g, _, hg⟩
    exact (mergeProfile_realization_iff_criterion left right height horder hpos).mp ⟨g, hg⟩
  · exact positive_bounded_mergeProfile left right height K horder hK hpos hbound

theorem MergeProfile.partition_iff
    {left right : I → Fin (n + 1)} {height : I → ℕ} {g : Fin n → ℕ}
    (h : MergeProfile left right height g) (i : I) (k : ℕ) :
    levelPartition g k (left i) (right i) ↔ height i ≤ k :=
  h i k

/-- The certificate yields the complete bounded hierarchy on the chosen
finite leaf order, together with its exact prescribed merge heights. -/
theorem positive_bounded_partition_realization
    (left right : I → Fin (n + 1)) (height : I → ℕ) (K : ℕ)
    (horder : ∀ i, left i ≤ right i) (hK : 0 < K)
    (hpos : ∀ i, 0 < height i) (hbound : ∀ i, height i ≤ K)
    (h : W19HeightConstraints.Criterion
      (fun i => gapInterval (left i) (right i)) height) :
    ∃ g : Fin n → ℕ, (∀ a, 1 ≤ g a ∧ g a ≤ K) ∧
      StrictMono (levelCode g 0) ∧ (∀ a, levelCode g K a = 0) ∧
      Monotone (levelPartition g) ∧
      (∀ i k, levelPartition g k (left i) (right i) ↔ height i ≤ k) := by
  obtain ⟨g, hg, hm⟩ :=
    positive_bounded_mergeProfile left right height K horder hK hpos hbound h
  refine ⟨g, hg, levelCode_zero_strictMono g (fun a => (hg a).1),
    levelCode_top g K (fun a => (hg a).2), ?_, hm.partition_iff⟩
  intro j k hjk
  exact levelPartition_nested g hjk

end W19GapTreeRealization
