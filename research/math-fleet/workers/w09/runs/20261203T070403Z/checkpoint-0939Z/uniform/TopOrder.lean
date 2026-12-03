import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finite upper-set comparisons for signed weight grids in MO 121687. -/

namespace MO121687.TopOrder

open scoped BigOperators

variable {α β 𝕜 : Type*} [Preorder α] [Preorder β]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Being an upper set is understood relative to a finite support. -/
def UpperIn (s t : Finset α) : Prop :=
  ∀ ⦃i j⦄, i ∈ t → j ∈ s → i ≤ j → j ∈ t

/-- Every relative upper set has nonnegative signed mass. -/
def UpperMass (s : Finset α) (w : α → 𝕜) : Prop :=
  ∀ t ⊆ s, UpperIn s t → 0 ≤ ∑ i ∈ t, w i

/-- Remove the lowest level of a nonnegative increasing test to pass from upper
set indicators to every nonnegative increasing test. -/
theorem weighted_sum_nonneg {s : Finset α} {w f : α → 𝕜}
    (hw : UpperMass s w) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hmono : MonotoneOn f (s : Set α)) : 0 ≤ ∑ i ∈ s, f i * w i := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
      let t := s.filter (fun i => f a < f i)
      have hts : t ⊆ s := Finset.filter_subset _ _
      have hlt : t ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hts, ?_⟩
        intro heq
        have hat : a ∈ t := heq.symm ▸ ha
        simp [t] at hat
      have hut : UpperIn s t := by
        intro i j hi hj hij
        obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hj, hfi.trans_le (hmono his hj hij)⟩
      have hwt : UpperMass t w := by
        intro u hu huu
        apply hw u (hu.trans hts)
        intro i j hi hj hij
        exact huu hi (hut (hu hi) hj hij) hij
      have hsmall := ih t hlt hwt
        (f := fun i => f i - f a)
        (fun i hit => sub_nonneg.mpr (hmin i (hts hit)))
        (fun i hi j hj hij => sub_le_sub_right (hmono (hts hi) (hts hj) hij) _)
      have htotal : 0 ≤ ∑ i ∈ s, w i := hw s (by rfl) (by intro i j hi hj hij; exact hj)
      have hsame : (∑ i ∈ t, (f i - f a) * w i) =
          ∑ i ∈ s, (f i - f a) * w i := by
        apply Finset.sum_subset hts
        intro i his hit
        have heq : f i = f a := by
          apply le_antisymm _ (hmin i his)
          exact le_of_not_gt (fun h => hit (Finset.mem_filter.mpr ⟨his, h⟩))
        rw [heq, sub_self, zero_mul]
      rw [hsame] at hsmall
      calc
        0 ≤ (∑ i ∈ s, (f i - f a) * w i) + f a * ∑ i ∈ s, w i :=
          add_nonneg hsmall (mul_nonneg (hf a ha) htotal)
        _ = ∑ i ∈ s, f i * w i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- Restriction to an upper subset preserves the comparison. -/
theorem upperMass_restrict {s u : Finset α} {w : α → 𝕜}
    (hw : UpperMass s w) (hus : u ⊆ s) (hu : UpperIn s u) : UpperMass u w := by
  intro t htu ht
  apply hw t (htu.trans hus)
  intro i j hi hj hij
  exact ht hi (hu (htu hi) hj hij) hij

/-- An increasing likelihood multiplier transfers all upper-set inequalities. -/
theorem upperMass_mul {s : Finset α} {w r : α → 𝕜}
    (hw : UpperMass s w) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hm : MonotoneOn r (s : Set α)) : UpperMass s (fun i => r i * w i) := by
  intro t hts ht
  exact weighted_sum_nonneg (upperMass_restrict hw hts ht)
    (fun i hi => hr i (hts hi)) (fun i hi j hj hij => hm (hts hi) (hts hj) hij)

/-- Signed-mass comparison in the usual two-measure form. -/
theorem test_sum_le {s : Finset α} {a b f : α → 𝕜}
    (hw : UpperMass s (fun i => b i - a i)) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hm : MonotoneOn f (s : Set α)) :
    ∑ i ∈ s, f i * a i ≤ ∑ i ∈ s, f i * b i := by
  have h := weighted_sum_nonneg hw hf hm
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using h

/-- Lift independent one-dimensional upper-set comparisons to any increasing
nonnegative test on their product. The total masses need not be normalized. -/
theorem product_test_sum_le {s : Finset α} {t : Finset β}
    {a b : α → 𝕜} {c d : β → 𝕜} {f : α → β → 𝕜}
    (hab : UpperMass s (fun i => b i - a i))
    (hcd : UpperMass t (fun j => d j - c j))
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ j ∈ t, 0 ≤ d j)
    (hf : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ f i j)
    (hmx : ∀ j ∈ t, MonotoneOn (fun i => f i j) (s : Set α))
    (hmy : ∀ i ∈ s, MonotoneOn (f i) (t : Set β)) :
    ∑ i ∈ s, (∑ j ∈ t, f i j * c j) * a i ≤
      ∑ i ∈ s, (∑ j ∈ t, f i j * d j) * b i := by
  calc
    _ ≤ ∑ i ∈ s, (∑ j ∈ t, f i j * d j) * a i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (test_sum_le hcd (hf i hi) (hmy i hi)) (ha i hi)
    _ ≤ _ := by
      apply test_sum_le hab
      · intro i hi
        exact Finset.sum_nonneg (fun j hj => mul_nonneg (hf i hi j hj) (hd j hj))
      · intro i hi k hk hik
        exact Finset.sum_le_sum (fun j hj =>
          mul_le_mul_of_nonneg_right (hmx j hj hi hk hik) (hd j hj))

/-- On a finite chain, testing each tail suffices for every upper set. -/
theorem upperMass_of_tail_sums {ι : Type*} [LinearOrder ι] {s : Finset ι} {w : ι → 𝕜}
    (h : ∀ i ∈ s, 0 ≤ ∑ j ∈ s.filter (fun j => i ≤ j), w j) : UpperMass s w := by
  classical
  intro t hts ht
  by_cases hne : t.Nonempty
  · let i := t.min' hne
    have hi : i ∈ t := Finset.min'_mem _ _
    have heq : t = s.filter (fun j => i ≤ j) := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_filter.mpr ⟨hts hj, t.min'_le j hj⟩
      · intro hj
        obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
        exact ht hi hjs hij
    rw [heq]
    exact h i (hts hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end MO121687.TopOrder
