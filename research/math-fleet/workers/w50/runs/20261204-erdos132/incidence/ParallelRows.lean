import AngularBound
import PlanarGram

namespace Erdos132.ParallelRows

open Erdos132.CollinearRare Erdos132.AngularCount Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Orient the displacement to have nonnegative first coordinate.
Its length and signed height difference determine the resulting vector. -/
private noncomputable def displacement (d t : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.sqrt (d^2 - t^2), t]

private theorem reconstruct (x y : Plane) (d : ℝ)
    (length : dist x y = d) (forward : 0 ≤ x 0 - y 0) :
    displacement d (x 1 - y 1) = x - y := by
  have energy := Erdos132.PlanarGram.sqDist_coords x y
  rw [Erdos132.PlanarGram.sqDist, length] at energy
  have square : d^2 - (x 1 - y 1)^2 = (x 0 - y 0)^2 := by linarith
  have root : Real.sqrt (d^2 - (x 1 - y 1)^2) = x 0 - y 0 := by
    rw [square, Real.sqrt_sq forward]
  ext i
  fin_cases i <;> simp [displacement, PiLp.sub_apply, root]

/-- Count the axes of any given length by the possible signed height gaps. -/
theorem axes_le_gaps (A : Finset Plane) (H : Finset ℝ)
    (gap : ∀ x ∈ A, ∀ y ∈ A, x 1 - y 1 ∈ H) (d : ℝ) :
    (axes A d).card ≤ H.card := by
  classical
  let f (t : ℝ) := axis (displacement d t)
  have ordered (x y : Plane) (hx : x ∈ A) (hy : y ∈ A)
      (len : dist x y = d) (dir : 0 ≤ x 0 - y 0) : axis (x - y) ∈ H.image f := by
    exact mem_image.mpr ⟨x 1 - y 1, gap x hx y hy, congrArg axis (reconstruct x y d len dir)⟩
  have cover : axes A d ⊆ H.image f := by
    intro k hk
    obtain ⟨⟨x,y⟩, he, rfl⟩ := mem_image.mp hk
    obtain ⟨hedge, len⟩ := mem_filter.mp he
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hedge
    change axis (x - y) ∈ H.image f
    by_cases dir : 0 ≤ x 0 - y 0
    · exact ordered x y hx hy len dir
    · have flip : axis (x-y) = axis (y-x) := by
        rw [show y-x = -(x-y) by abel]
        simpa only [axis, neg_neg] using (Finset.pair_comm (x-y) (-(x-y)))
      rw [flip]
      exact ordered y x hy hx ((dist_comm y x).trans len) (by linarith)
  exact (card_le_card cover).trans card_image_le

/-- With k heights, at most k² − k + 1 signed gaps are possible. -/
theorem axes_le_levels (A : Finset Plane) (L : Finset ℝ)
    (level : ∀ x ∈ A, x 1 ∈ L) (d : ℝ) :
    (axes A d).card ≤ L.card * L.card - L.card + 1 := by
  classical
  let diffs := L.offDiag.image (fun p : ℝ × ℝ => p.1 - p.2)
  let H := insert (0 : ℝ) diffs
  have gap (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) : x 1 - y 1 ∈ H := by
    by_cases h : x 1 = y 1
    · simp [H, h]
    · exact mem_insert_of_mem (mem_image.mpr
        ⟨(x 1,y 1), mem_offDiag.mpr ⟨level x hx,level y hy,h⟩, rfl⟩)
  have size : diffs.card ≤ L.offDiag.card := card_image_le
  calc
    (axes A d).card ≤ H.card := axes_le_gaps A H gap d
    _ ≤ diffs.card + 1 := card_insert_le _ _
    _ ≤ L.offDiag.card + 1 := Nat.add_le_add_right size 1
    _ = _ := by rw [offDiag_card]

/-- Uniform quantitative divergence on every fixed number of horizontal rows. -/
theorem card_le (A : Finset Plane) (L : Finset ℝ) (level : ∀ x ∈ A, x 1 ∈ L) :
    let B := L.card * L.card - L.card + 1
    A.card ≤ ((rareDistances A).card * B + 1) * B := by
  apply Erdos132.AngularBound.card_le_angular A _ (by omega)
  exact axes_le_levels A L level

/-- For two horizontal rows, the signed height gaps give at most three axes
at each length. The bound is uniform in the heights and horizontal coordinates. -/
theorem two_rows (A : Finset Plane) (L : Finset ℝ) (level : ∀ x ∈ A, x 1 ∈ L)
    (two : L.card ≤ 2) : A.card ≤ 9 * (rareDistances A).card + 3 := by
  have cases : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
  have cap : L.card * L.card - L.card + 1 ≤ 3 := by
    rcases cases with h | h | h <;> rw [h] <;> decide
  have bound := Erdos132.AngularBound.card_le_angular A 3 (by decide)
    (fun d => (axes_le_levels A L level d).trans cap)
  omega

end Erdos132.ParallelRows

#print axioms Erdos132.ParallelRows.axes_le_gaps
#print axioms Erdos132.ParallelRows.axes_le_levels
#print axioms Erdos132.ParallelRows.card_le
#print axioms Erdos132.ParallelRows.two_rows
