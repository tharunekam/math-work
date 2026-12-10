import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat

/-!
# The finite weighted mixed-gap degree bound

This formalizes inequality (39) in the released weighted-incidence argument of
session `sess-20261209-1418-polarized-9c42`, following W96, session 3727, and the
mixed-sumset argument of session e7c4. A fixed natural gap has at most `2 * K`
distinct other natural gaps at positive distance at most `K`. Summing this exact
degree estimate gives the weighted bound, with no contribution from inactive
low pairs. The final variant applies to any injectively gap-labelled remote
family, so a Sidon difference-uniqueness proof supplies precisely its premise.

This is a finite support theorem; it does not settle the registered Erdős 1191
bounded-positive-means statement. Formalization: sess-20261210-0111-c022.
-/

namespace WeightedMixedDegreeC022

open Finset

/-- Remote gap labels at positive distance at most `K` from the low gap `d`. -/
def neighbors (D : Finset ℕ) (d K : ℕ) : Finset ℕ :=
  D.filter fun e => 0 < Nat.dist d e ∧ Nat.dist d e ≤ K

/-- Every nearby label belongs to one of the two one-sided intervals of length
at most `K`. The left interval is truncated at zero automatically. -/
theorem neighbors_subset_intervals (D : Finset ℕ) (d K : ℕ) :
    neighbors D d K ⊆ Ico (d - K) d ∪ Ioc d (d + K) := by
  intro e he
  have hdist := (mem_filter.mp he).2
  by_cases hlt : e < d
  · apply mem_union.mpr
    left
    apply mem_Ico.mpr
    rw [Nat.dist_eq_sub_of_le_right hlt.le] at hdist
    exact ⟨by omega, hlt⟩
  · apply mem_union.mpr
    right
    apply mem_Ioc.mpr
    have hle : d ≤ e := by omega
    rw [Nat.dist_eq_sub_of_le hle] at hdist
    omega

/-- The degree estimate counts distinct natural gap labels. It also holds for
`K = 0` and for `d < K`. -/
theorem card_neighbors_le (D : Finset ℕ) (d K : ℕ) :
    (neighbors D d K).card ≤ 2 * K := by
  calc
    (neighbors D d K).card ≤ (Ico (d - K) d ∪ Ioc d (d + K)).card :=
      card_le_card (neighbors_subset_intervals D d K)
    _ ≤ (Ico (d - K) d).card + (Ioc d (d + K)).card := card_union_le _ _
    _ ≤ 2 * K := by simp only [Nat.card_Ico, Nat.card_Ioc]; omega

/-- Low indices whose gap has at least one nearby remote gap. -/
def active {α : Type*} (s : Finset α) (D : Finset ℕ) (gap : α → ℕ)
    (K : ℕ) : Finset α :=
  s.filter fun x => (neighbors D (gap x) K).Nonempty

/-- Inequality (39): the total mixed weight is at most `2 * K` times the total
weight of the participating low indices. For low pairs `(a,b)`, take
`gap (a,b) = b - a` and `wt (a,b) = w a * w b`. -/
theorem weighted_degree_le {α : Type*} (s : Finset α) (D : Finset ℕ)
    (gap wt : α → ℕ) (K : ℕ) :
    (∑ x ∈ s, wt x * (neighbors D (gap x) K).card) ≤
      2 * K * ∑ x ∈ active s D gap K, wt x := by
  classical
  have restrict :
      (∑ x ∈ active s D gap K, wt x * (neighbors D (gap x) K).card) =
        ∑ x ∈ s, wt x * (neighbors D (gap x) K).card := by
    apply sum_subset (filter_subset _ _)
    intro x hx hnot
    have hempty : neighbors D (gap x) K = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro hne
      exact hnot (mem_filter.mpr ⟨hx, hne⟩)
    simp [hempty]
  rw [← restrict, mul_sum]
  apply sum_le_sum
  intro x _
  calc
    wt x * (neighbors D (gap x) K).card ≤ wt x * (2 * K) :=
      Nat.mul_le_mul_left _ (card_neighbors_le D (gap x) K)
    _ = 2 * K * wt x := Nat.mul_comm _ _

/-- Nearby remote objects, before replacing objects by their distinct gap
labels. In the Sidon application the objects are increasing remote mark pairs. -/
def neighborIndices {β : Type*} (T : Finset β) (label : β → ℕ)
    (d K : ℕ) : Finset β :=
  T.filter fun y => 0 < Nat.dist d (label y) ∧ Nat.dist d (label y) ≤ K

/-- Passing from remote objects to their labels gives exactly the nearby-label
set, independently of injectivity. -/
theorem neighborIndices_image {β : Type*} (T : Finset β) (label : β → ℕ)
    (d K : ℕ) :
    (neighborIndices T label d K).image label = neighbors (T.image label) d K := by
  classical
  ext e
  simp only [neighborIndices, neighbors, mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hd⟩
  · rintro ⟨⟨y, hy, rfl⟩, hd⟩
    exact ⟨y, ⟨hy, hd⟩, rfl⟩

/-- Under distinct remote labels the object degree equals the label degree.
There is no extra multiplicity factor. -/
theorem card_neighborIndices_eq {β : Type*} (T : Finset β) (label : β → ℕ)
    (hinj : Set.InjOn label (T : Set β)) (d K : ℕ) :
    (neighborIndices T label d K).card = (neighbors (T.image label) d K).card := by
  classical
  rw [← neighborIndices_image]
  symm
  apply card_image_of_injOn
  intro y hy z hz heq
  exact hinj (mem_filter.mp hy).1 (mem_filter.mp hz).1 heq

/-- The object-level degree bound follows from label injectivity, rather than
being assumed. -/
theorem card_neighborIndices_le {β : Type*} (T : Finset β) (label : β → ℕ)
    (hinj : Set.InjOn label (T : Set β)) (d K : ℕ) :
    (neighborIndices T label d K).card ≤ 2 * K := by
  rw [card_neighborIndices_eq T label hinj]
  exact card_neighbors_le _ _ _

/-- Direct remote-object form of (39), with the injectivity premise supplied by
Sidon uniqueness. Each low object may have its own arbitrary nonnegative
natural weight. -/
theorem weighted_degree_le_of_injective_labels {α β : Type*}
    (s : Finset α) (T : Finset β) (gap wt : α → ℕ) (label : β → ℕ)
    (hinj : Set.InjOn label (T : Set β)) (K : ℕ) :
    (∑ x ∈ s, wt x * (neighborIndices T label (gap x) K).card) ≤
      2 * K * ∑ x ∈ s.filter (fun x => (neighborIndices T label (gap x) K).Nonempty),
        wt x := by
  classical
  have hnonempty (d : ℕ) :
      (neighborIndices T label d K).Nonempty ↔
        (neighbors (T.image label) d K).Nonempty := by
    rw [← card_pos, ← card_pos, card_neighborIndices_eq T label hinj]
  simpa only [card_neighborIndices_eq T label hinj, hnonempty, active] using
    weighted_degree_le s (T.image label) gap wt K

end WeightedMixedDegreeC022
