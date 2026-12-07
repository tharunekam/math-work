import UpperCircleExcess

namespace PinnedPencils.ArcIncidence
open Finset
open scoped Classical

/-- Each centre may select an arbitrary subset of its own K largest
realized radii. The finite centre and target sets need not intersect. -/
theorem local_of_top (A W : Finset Point) (P : Point → Finset ℝ) (K : ℕ)
    (select : ∀ w ∈ W, P w ⊆ top K (pinnedSpectrum A w)) :
    LocalUpper A W P K := by
  intro w hw r hr
  exact (mem_top.mp (select w hw hr)).2

/-- Sites hit at w which also have an equally close or closer selected centre. -/
noncomputable def contested (A W : Finset Point) (P : Point → Finset ℝ) (w : Point) :=
  A.filter (fun x => dist x w ∈ P w ∧
    ∃ v ∈ W, v ≠ w ∧ dist x v ∈ P v ∧ dist x v ≤ dist x w)

/-- Sites for which w is the unique closest centre among the selected hits. -/
noncomputable def strictlyNearest (A W : Finset Point) (P : Point → Finset ℝ) (w : Point) :=
  A.filter (fun x => dist x w ∈ P w ∧
    ∀ v ∈ W, v ≠ w → dist x v ∈ P v → dist x w < dist x v)

theorem contested_eq (A W : Finset Point) (P : Point → Finset ℝ) (w : Point) :
    contested A W P w = (P w).biUnion (localCharge A W P w) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨xa,selected,witness⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨dist x w,selected,mem_filter.mpr ⟨xa,rfl,witness⟩⟩
  · intro hx
    obtain ⟨r,selected,hit⟩ := mem_biUnion.mp hx
    obtain ⟨xa,atRadius,witness⟩ := mem_filter.mp hit
    subst r
    exact mem_filter.mpr ⟨xa,selected,witness⟩

theorem contested_card (A W : Finset Point) (P : Point → Finset ℝ) (K : ℕ)
    (positive : 0 < K) (upper : LocalUpper A W P K) (w : Point) :
    (contested A W P w).card ≤ (4*K-2)*(P w).card := by
  classical
  rw [contested_eq]
  have coefficient : 2*(2*(K-1)+1) = 4*K-2 := by omega
  calc
    _ ≤ ∑ r ∈ P w, (localCharge A W P w r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ P w, (4*K-2) := sum_le_sum (fun r _ => by
      simpa only [coefficient] using local_charge_card A W P K upper w r)
    _ = _ := by simp [Nat.mul_comm]

theorem nearest_disjoint (A W : Finset Point) (P : Point → Finset ℝ)
    {w v : Point} (hw : w ∈ W) (hv : v ∈ W) (different : w ≠ v) :
    Disjoint (strictlyNearest A W P w) (strictlyNearest A W P v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x xw xv
  obtain ⟨_,hitW,nearW⟩ := mem_filter.mp xw
  obtain ⟨_,hitV,nearV⟩ := mem_filter.mp xv
  exact (lt_asymm (nearW v hv (Ne.symm different) hitV)) (nearV w hw different hitW)

theorem partition_row (A W : Finset Point) (P : Point → Finset ℝ) (w : Point) :
    A.filter (fun x => dist x w ∈ P w) = strictlyNearest A W P w ∪ contested A W P w ∧
    Disjoint (strictlyNearest A W P w) (contested A W P w) := by
  classical
  constructor
  · ext x
    constructor
    · intro hx
      obtain ⟨xa,hit⟩ := mem_filter.mp hx
      by_cases other : ∃ v ∈ W, v ≠ w ∧ dist x v ∈ P v ∧ dist x v ≤ dist x w
      · exact mem_union_right _ (mem_filter.mpr ⟨xa,hit,other⟩)
      · apply mem_union_left
        apply mem_filter.mpr
        refine ⟨xa,hit,?_⟩
        intro v hv ne selected
        exact lt_of_not_ge (fun rev => other ⟨v,hv,ne,selected,rev⟩)
    · intro hx
      rcases mem_union.mp hx with h|h
      · have h' := mem_filter.mp h
        exact mem_filter.mpr ⟨h'.1,h'.2.1⟩
      · have h' := mem_filter.mp h
        exact mem_filter.mpr ⟨h'.1,h'.2.1⟩
  · apply Finset.disjoint_left.mpr
    intro x near charged
    have minimal := (mem_filter.mp near).2.2
    obtain ⟨v,hv,ne,selected,rev⟩ := (mem_filter.mp charged).2.2
    exact (not_lt_of_ge rev) (minimal v hv ne selected)

/-- Localized selected incidence bound, with the size of each centre's
actual palette in the error term. No assumption about membership of W in A. -/
theorem local_rank_incidence (A X W : Finset Point) (subset : X ⊆ A)
    (P : Point → Finset ℝ) (K : ℕ) (positive : 0 < K)
    (rank : LocalUpper A W P K) :
    (∑ x ∈ X, (W.filter (fun w => dist x w ∈ P w)).card) ≤
      X.card + (4*K-2)*(∑ w ∈ W, (P w).card) := by
  classical
  let hits (x : Point) := (W.filter (fun w => dist x w ∈ P w)).card
  have low : (∑ x ∈ X, (hits x-1)) ≤ ∑ x ∈ A, (hits x-1) :=
    sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
  have cap := local_palette_excess A W P K rank
  have coefficient : 2*(2*(K-1)+1) = 4*K-2 := by omega
  rw [coefficient, ← Finset.sum_mul] at cap
  calc
    _ ≤ ∑ x ∈ X, (1+(hits x-1)) := sum_le_sum (fun x _ => by
      change hits x ≤ 1+(hits x-1)
      omega)
    _ = X.card + ∑ x ∈ X, (hits x-1) := by rw [sum_add_distrib]; simp
    _ ≤ X.card + (4*K-2)*(∑ w ∈ W, (P w).card) := by
      apply Nat.add_le_add_left
      exact low.trans (by simpa only [Nat.mul_comm] using cap)

end PinnedPencils.ArcIncidence
#print axioms PinnedPencils.ArcIncidence.contested_card
#print axioms PinnedPencils.ArcIncidence.partition_row
#print axioms PinnedPencils.ArcIncidence.nearest_disjoint
#print axioms PinnedPencils.ArcIncidence.local_rank_incidence
