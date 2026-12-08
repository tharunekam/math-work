module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Finite leave cuts in the Erdős 552(ii) graph problem. Here a and b count
neighbors of each vertex on the two sides. The cut counting identities are
derived by ordered common-neighbor counts in the accompanying graph proof.
-/
public section

namespace Erdos552.LeaveCut

/-- The exact energy of a cut. The three supplied counts come from the two
internal ordered-pair counts and the cross-pair count of a C₄-free graph. -/
theorem energy {V : Type*} [Fintype V] (a b : V → ℤ) (p q hs ht boundary : ℤ)
    (hss : ∑ v, (a v) ^ 2 = p ^ 2 - hs + boundary)
    (htt : ∑ v, (b v) ^ 2 = q ^ 2 - ht + boundary)
    (hst : ∑ v, a v * b v = p * q - boundary) :
    (p + q) ^ 2 * boundary = q ^ 2 * hs + p ^ 2 * ht +
      ∑ v, (q * a v - p * b v) ^ 2 := by
  have e : (∑ v, (q * a v - p * b v) ^ 2) =
      q ^ 2 * (∑ v, (a v) ^ 2) + p ^ 2 * (∑ v, (b v) ^ 2)
        - (2 * p * q) * (∑ v, a v * b v) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [e, hss, htt, hst]
  ring

/-- Integral lower bound on the number of crossing leave edges. -/
theorem boundary_bound {V : Type*} [Fintype V] (a b : V → ℤ) (p q hs ht boundary : ℤ)
    (hss : ∑ v, (a v) ^ 2 = p ^ 2 - hs + boundary)
    (htt : ∑ v, (b v) ^ 2 = q ^ 2 - ht + boundary)
    (hst : ∑ v, a v * b v = p * q - boundary) :
    p ^ 2 * (hs + ht) + (q - p) * (p + q) * hs ≤ (p + q) ^ 2 * boundary := by
  rw [energy a b p q hs ht boundary hss htt hst]
  have h : 0 ≤ ∑ v, (q * a v - p * b v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  linarith only [h, show p ^ 2 * (hs + ht) + (q - p) * (p + q) * hs =
    q ^ 2 * hs + p ^ 2 * ht by ring]

/-- A nonempty union of components with nonnegative surplus occupies strictly
more than half of all vertices if the total surplus is positive. -/
theorem majority_of_closed_cut {p q hs ht : ℤ} (hp : 0 < p) (hs0 : 0 ≤ hs)
    (htotal : 0 < hs + ht)
    (hcut : p ^ 2 * (hs + ht) + (q - p) * (p + q) * hs ≤ 0) : q < p := by
  by_contra! h
  have hpositive := mul_pos (sq_pos_of_pos hp) htotal
  have hnonnegative : 0 ≤ (q - p) * (p + q) * hs :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (by omega)) hs0
  omega

/-- Count common neighbors with one endpoint on each side, first by the common
neighbor and then by the two endpoints. -/
theorem row_product {W U V : Type*} [Fintype W] [Fintype U] [Fintype V]
    (a : W → U → ℤ) (b : W → V → ℤ) :
    (∑ w, (∑ i, a w i) * (∑ j, b w j)) = ∑ i, ∑ j, ∑ w, a w i * b w j := by
  calc
    _ = ∑ w, ∑ i, ∑ j, a w i * b w j := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ w, ∑ j, a w i * b w j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Within one side of the cut the diagonal common-neighbor count is the
degree; off the diagonal each missing common neighbor is one leave edge. -/
private theorem internal_count {W U : Type*} [Fintype W] [Fintype U] [DecidableEq U]
    (a : W → U → ℤ) (l : U → U → ℤ) (g : U → ℤ)
    (h : ∀ i j, ∑ w, a w i * a w j = 1 - l i j + if i = j then g i - 1 else 0) :
    (∑ w, (∑ i, a w i) ^ 2) = (Fintype.card U : ℤ) ^ 2 -
      (∑ i, ∑ j, l i j) + (∑ i, g i) - Fintype.card U := by
  simp only [pow_two]
  rw [row_product]
  simp_rw [h]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private theorem cross_count {W U V : Type*} [Fintype W] [Fintype U] [Fintype V]
    (a : W → U → ℤ) (b : W → V → ℤ) (l : U → V → ℤ)
    (h : ∀ i j, ∑ w, a w i * b w j = 1 - l i j) :
    (∑ w, (∑ i, a w i) * (∑ j, b w j)) =
      (Fintype.card U : ℤ) * Fintype.card V - ∑ i, ∑ j, l i j := by
  rw [row_product]
  simp_rw [h]
  simp [Finset.sum_sub_distrib]

/-- Surplus of one side: internal leave degrees count twice, every boundary
edge counts once, and each original degree is subtracted once. -/
def surplus {U : Type*} [Fintype U] (l : U → U → ℤ) (g : U → ℤ) (boundary : ℤ) : ℤ :=
  (∑ i, ∑ j, l i j) + boundary - (∑ i, g i) + Fintype.card U

/-- Boundary bound directly from the pointwise common-neighbor rule of a
quadrilateral-free graph. The columns index the two parts and the rows index
possible common neighbors. All entries are actual adjacency/leave indicators
in the graph application. -/
theorem graph_boundary {W U V : Type*} [Fintype W] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (a : W → U → ℤ) (b : W → V → ℤ)
    (lu : U → U → ℤ) (lv : V → V → ℤ) (cross : U → V → ℤ)
    (gu : U → ℤ) (gv : V → ℤ)
    (hu : ∀ i j, ∑ w, a w i * a w j = 1 - lu i j + if i = j then gu i - 1 else 0)
    (hv : ∀ i j, ∑ w, b w i * b w j = 1 - lv i j + if i = j then gv i - 1 else 0)
    (hc : ∀ i j, ∑ w, a w i * b w j = 1 - cross i j) :
    let p : ℤ := Fintype.card U
    let q : ℤ := Fintype.card V
    let boundary := ∑ i, ∑ j, cross i j
    let hs := surplus lu gu boundary
    let ht := surplus lv gv boundary
    p ^ 2 * (hs + ht) + (q - p) * (p + q) * hs ≤ (p + q) ^ 2 * boundary := by
  dsimp only
  apply boundary_bound (fun w => ∑ i, a w i) (fun w => ∑ j, b w j)
  · rw [internal_count a lu gu hu]
    unfold surplus
    ring
  · rw [internal_count b lv gv hv]
    unfold surplus
    ring
  · exact cross_count a b cross hc

end Erdos552.LeaveCut

#print axioms Erdos552.LeaveCut.energy
#print axioms Erdos552.LeaveCut.boundary_bound
#print axioms Erdos552.LeaveCut.majority_of_closed_cut

#print axioms Erdos552.LeaveCut.graph_boundary
