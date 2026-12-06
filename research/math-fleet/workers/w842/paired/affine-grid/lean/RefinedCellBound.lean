import Mathlib

/-!
# A twenty-four-anchor bound for the affine paired-edge construction

A selected label contributes two anchors. In each layer, selected cells are
bounded by the number of selected labels and by the product of the two
endpoint counts. Four selected labels can form a complete two-by-two
rectangle in at most two layers.

These assumptions imply at most fourteen fully selected cells on twenty-four
anchors. The final theorem applies this bound to a monotone palette function
whose color identifications remove two colors for each fully selected cell.
The affine incidence construction is a separate input to this arithmetic lemma.
-/

namespace Erickson.AffineGrid

open scoped BigOperators

private theorem ratio_one {b c e : ℕ}
    (labelBound : e ≤ 1) (edgeBound : e ≤ b * c) :
    2 * e ≤ b + c := by
  by_cases enough : 2 ≤ b + c
  · omega
  · have hb : b ≤ 1 := by omega
    have hc : c ≤ 1 := by omega
    interval_cases b <;> interval_cases c <;> omega

private theorem ratio_two {b c e : ℕ}
    (labelBound : e ≤ 2) (edgeBound : e ≤ b * c) :
    3 * e ≤ 2 * (b + c) := by
  by_cases enough : 3 ≤ b + c
  · omega
  · have hb : b ≤ 2 := by omega
    have hc : c ≤ 2 := by omega
    interval_cases b <;> interval_cases c <;> omega

private theorem ratio_three {b c e : ℕ}
    (labelBound : e ≤ 3) (edgeBound : e ≤ b * c) :
    4 * e ≤ 3 * (b + c) := by
  by_cases enough : 4 ≤ b + c
  · omega
  · have hb : b ≤ 3 := by omega
    have hc : c ≤ 3 := by omega
    interval_cases b <;> interval_cases c <;> omega

private theorem small_endpoint_product {b c : ℕ} (endpoints : b + c ≤ 4) :
    b * c ≤ b + c := by
  have hb : b ≤ 4 := by omega
  have hc : c ≤ 4 := by omega
  interval_cases b <;> interval_cases c <;> omega

private theorem ratio_five {b c e : ℕ}
    (labelBound : e ≤ 5) (edgeBound : e ≤ b * c) :
    e ≤ b + c := by
  by_cases enough : 5 ≤ b + c
  · omega
  · exact edgeBound.trans (small_endpoint_product (by omega))

private theorem ratio_seven {b c e : ℕ}
    (labelBound : e ≤ 7) (edgeBound : e ≤ b * c) :
    5 * e ≤ 6 * (b + c) := by
  by_cases enough : 6 ≤ b + c
  · omega
  · have hb : b ≤ 5 := by omega
    have hc : c ≤ 5 := by omega
    interval_cases b <;> interval_cases c <;> omega

private theorem ratio_nine {b c e : ℕ}
    (labelBound : e ≤ 9) (edgeBound : e ≤ b * c) :
    2 * e ≤ 3 * (b + c) := by
  by_cases enough : 6 ≤ b + c
  · omega
  · have hb : b ≤ 5 := by omega
    have hc : c ≤ 5 := by omega
    interval_cases b <;> interval_cases c <;> omega

private theorem four_label_layer {b c e : ℕ}
    (labelBound : e ≤ 4) (edgeBound : e ≤ b * c) :
    5 * e ≤ 4 * (b + c) +
      4 * (if b = 2 ∧ c = 2 ∧ e = 4 then 1 else 0) := by
  by_cases enough : 5 ≤ b + c
  · omega
  · have hb : b ≤ 4 := by omega
    have hc : c ≤ 4 := by omega
    interval_cases b <;> interval_cases c <;> interval_cases e <;>
      norm_num at *

private theorem sum_ratio {ι : Type*} (layers : Finset ι)
    (a b : ℕ) (cells endpoints : ι → ℕ)
    (bound : ∀ i ∈ layers, a * cells i ≤ b * endpoints i) :
    a * (∑ i ∈ layers, cells i) ≤ b * (∑ i ∈ layers, endpoints i) := by
  simpa only [Finset.mul_sum] using
    (Finset.sum_le_sum (fun i hi => bound i hi))

/-- At most fourteen cells can be fully selected among twenty-four anchors. -/
theorem cell_count_le_fourteen {ι : Type*} (layers : Finset ι)
    (labels : ℕ) (left right cells : ι → ℕ)
    (labelBound : ∀ i ∈ layers, cells i ≤ labels)
    (edgeBound : ∀ i ∈ layers, cells i ≤ left i * right i)
    (anchorBound : 2 * labels + (∑ i ∈ layers, (left i + right i)) ≤ 24)
    (rectangleBound : labels = 4 →
      (layers.filter (fun i => left i = 2 ∧ right i = 2 ∧ cells i = 4)).card ≤ 2) :
    (∑ i ∈ layers, cells i) ≤ 14 := by
  classical
  by_cases one : labels ≤ 1
  · have bound := sum_ratio layers 2 1 cells (fun i => left i + right i)
      (fun i hi => by
        simpa only [Nat.one_mul] using
          ratio_one ((labelBound i hi).trans one) (edgeBound i hi))
    omega
  by_cases two : labels ≤ 2
  · have bound := sum_ratio layers 3 2 cells (fun i => left i + right i)
      (fun i hi => ratio_two ((labelBound i hi).trans two) (edgeBound i hi))
    omega
  by_cases three : labels ≤ 3
  · have bound := sum_ratio layers 4 3 cells (fun i => left i + right i)
      (fun i hi => ratio_three ((labelBound i hi).trans three) (edgeBound i hi))
    omega
  by_cases four : labels = 4
  · have layerBounds := Finset.sum_le_sum (fun i hi =>
      four_label_layer
        (show cells i ≤ 4 by have h := labelBound i hi; omega)
        (edgeBound i hi))
    have indicators :
        (∑ i ∈ layers, if left i = 2 ∧ right i = 2 ∧ cells i = 4 then (1 : ℕ) else 0) =
          (layers.filter (fun i => left i = 2 ∧ right i = 2 ∧ cells i = 4)).card :=
      (Finset.card_filter _ _).symm
    have totalBound :
        5 * (∑ i ∈ layers, cells i) ≤
          4 * (∑ i ∈ layers, (left i + right i)) +
          4 * (layers.filter (fun i => left i = 2 ∧ right i = 2 ∧ cells i = 4)).card := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, indicators] using layerBounds
    have rectangles := rectangleBound four
    omega
  by_cases five : labels ≤ 5
  · have bound := sum_ratio layers 1 1 cells (fun i => left i + right i)
      (fun i hi => by
        simpa only [Nat.one_mul] using
          ratio_five ((labelBound i hi).trans five) (edgeBound i hi))
    omega
  by_cases seven : labels ≤ 7
  · have bound := sum_ratio layers 5 6 cells (fun i => left i + right i)
      (fun i hi => ratio_seven ((labelBound i hi).trans seven) (edgeBound i hi))
    omega
  by_cases nine : labels ≤ 9
  · have bound := sum_ratio layers 2 3 cells (fun i => left i + right i)
      (fun i hi => ratio_nine ((labelBound i hi).trans nine) (edgeBound i hi))
    omega
  have endpointTotal : (∑ i ∈ layers, (left i + right i)) ≤ 4 := by omega
  have pointwise : ∀ i ∈ layers, cells i ≤ left i + right i := by
    intro i hi
    have inTotal : left i + right i ≤ (∑ j ∈ layers, (left j + right j)) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (left j + right j)) hi
    exact (edgeBound i hi).trans (small_endpoint_product (by omega))
  have bound := Finset.sum_le_sum pointwise
  omega

def triangular (n : ℕ) : ℕ := n * (n - 1) / 2

/-- Small anchor sets avoid both internal palette sizes. -/
theorem excluded_small_palettes {order cells colors : ℕ}
    (small : order ≤ 24)
    (palette : colors + 2 * cells = triangular order)
    (lastOrder : order = 24 → cells ≤ 14) :
    colors ≠ 244 ∧ colors ≠ 246 := by
  by_cases last : order = 24
  · subst order
    have bound := lastOrder rfl
    norm_num [triangular] at palette
    omega
  · have range : order ≤ 23 := by omega
    interval_cases order <;> norm_num [triangular] at palette <;> omega

/-- Monotonicity extends the twenty-four-anchor exclusions to all finite subsets. -/
theorem excluded_palettes {V : Type*} (palette : Finset V → ℕ)
    (monotone : ∀ {A B : Finset V}, A ⊆ B → palette A ≤ palette B)
    (smallShape : ∀ S : Finset V, S.card ≤ 24 →
      ∃ cells : ℕ, palette S + 2 * cells = triangular S.card ∧
        (S.card = 24 → cells ≤ 14))
    (S : Finset V) :
    palette S ≠ 244 ∧ palette S ≠ 246 := by
  by_cases small : S.card ≤ 24
  · obtain ⟨cells, shape, bound⟩ := smallShape S small
    exact excluded_small_palettes small shape bound
  · obtain ⟨A, subset, card⟩ :=
      Finset.exists_subset_card_eq (show 24 ≤ S.card by omega)
    obtain ⟨cells, shape, bound⟩ := smallShape A (by omega)
    have cellBound := bound card
    have paletteBound := monotone subset
    rw [card] at shape
    norm_num [triangular] at shape
    omega

end Erickson.AffineGrid

#print axioms Erickson.AffineGrid.cell_count_le_fourteen
#print axioms Erickson.AffineGrid.excluded_small_palettes
#print axioms Erickson.AffineGrid.excluded_palettes
