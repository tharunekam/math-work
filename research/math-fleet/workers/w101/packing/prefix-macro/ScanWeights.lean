import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Card

open scoped BigOperators

namespace OblongPacking

/-- Sum the weights of every tile struck by every scan of a bounded square. -/
private theorem sum_scan_weights {ι : Type*} (tiles : Finset ι) (side : ℕ)
    (span : ι → Finset ℕ) (weight : ι → ℤ)
    (bounded : ∀ i ∈ tiles, span i ⊆ Finset.range side) :
    (∑ y ∈ Finset.range side, ∑ i ∈ tiles, if y ∈ span i then weight i else 0) =
      ∑ i ∈ tiles, ((span i).card : ℤ) * weight i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have hf : (Finset.range side).filter (fun y => y ∈ span i) = span i := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hy => ⟨bounded i hi hy, hy⟩⟩
  rw [hf, Finset.sum_const, nsmul_eq_mul]

/-- A scan weight certificate for any grid-square tiling by distinct oblongs.
Each k-span is seen k+1 times from the perpendicular direction, and the
(k+1)-span is seen k times. The bound is independent of tile orientation. -/
theorem oblong_scan_weight_bound (labels : Finset ℕ) (side : ℕ)
    (rows cols : ℕ → Finset ℕ) (wide : ℕ → Bool) (short long : ℕ → ℤ)
    (boundedRows : ∀ k ∈ labels, rows k ⊆ Finset.range side)
    (boundedCols : ∀ k ∈ labels, cols k ⊆ Finset.range side)
    (hrows : ∀ k ∈ labels, (rows k).card = if wide k then k else k+1)
    (hcols : ∀ k ∈ labels, (cols k).card = if wide k then k+1 else k)
    (horiz : ∀ y ∈ Finset.range side,
      (∑ k ∈ labels, if y ∈ rows k then (if wide k then long k else short k) else 0) ≤ 0)
    (vert : ∀ x ∈ Finset.range side,
      (∑ k ∈ labels, if x ∈ cols k then (if wide k then short k else long k) else 0) ≤ 0) :
    ∑ k ∈ labels, (((k+1 : ℕ) : ℤ) * short k + (k : ℤ) * long k) ≤ 0 := by
  have hr := Finset.sum_nonpos horiz
  have hc := Finset.sum_nonpos vert
  rw [sum_scan_weights labels side rows _ boundedRows] at hr
  rw [sum_scan_weights labels side cols _ boundedCols] at hc
  have combined := add_nonpos hr hc
  rw [← Finset.sum_add_distrib] at combined
  calc
    _ = ∑ k ∈ labels, (((rows k).card : ℤ) * (if wide k then long k else short k) +
        ((cols k).card : ℤ) * (if wide k then short k else long k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hrows k hk, hcols k hk]
      cases wide k <;> simp [add_comm]
    _ ≤ 0 := combined

end OblongPacking
