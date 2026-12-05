import HookModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace TableauFleet

open OMA.S_mo_270482

def rowPosition (μ : YoungDiagram) (m i : ℕ) : ℕ := μ.rowLen i + (m - 1 - i)
def colPosition (μ : YoungDiagram) (m j : ℕ) : ℕ := m + j - μ.colLen j

theorem bounds_of_rectangle {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (∀ i, μ.rowLen i ≤ n) ∧ (∀ j, μ.colLen j ≤ m) := by
  constructor
  · intro i
    by_contra! he
    have h : (i,n) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr he
    have hn := (Finset.mem_product.mp (hs h)).2
    exact (Nat.lt_irrefl n) (Finset.mem_range.mp hn)
  · intro j
    by_contra! he
    have h : (m,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr he
    have hm := (Finset.mem_product.mp (hs h)).1
    exact (Nat.lt_irrefl m) (Finset.mem_range.mp hm)

theorem rowPosition_lt {μ : YoungDiagram} {m n i : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hi : i < m) : rowPosition μ m i < m+n := by
  have h := (bounds_of_rectangle hs).1 i
  unfold rowPosition
  omega

theorem colPosition_lt {μ : YoungDiagram} {m n j : ℕ} (hj : j < n) :
    colPosition μ m j < m+n := by
  unfold colPosition
  omega

theorem rowPosition_anti {μ : YoungDiagram} {m i k : ℕ} (hik : i < k) (hk : k < m) :
    rowPosition μ m k < rowPosition μ m i := by
  have h := μ.rowLen_anti i k hik.le
  unfold rowPosition
  omega

theorem colPosition_mono {μ : YoungDiagram} {m n j k : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hjk : j < k) : colPosition μ m j < colPosition μ m k := by
  have hb := (bounds_of_rectangle hs).2 j
  have h := μ.colLen_anti j k hjk.le
  unfold colPosition
  omega

theorem boundary_cell_lt {μ : YoungDiagram} {m n i j : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hi : i < m) (hc : (i,j) ∈ μ) : colPosition μ m j < rowPosition μ m i := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have ht := YoungDiagram.mem_iff_lt_colLen.mp hc
  have hb := (bounds_of_rectangle hs).2 j
  unfold colPosition rowPosition
  omega

theorem boundary_missing_lt {μ : YoungDiagram} {m i j : ℕ} (hi : i < m) (h : (i,j) ∉ μ) :
    rowPosition μ m i < colPosition μ m j := by
  have hr : μ.rowLen i ≤ j := by
    by_contra! hh
    exact h (YoungDiagram.mem_iff_lt_rowLen.mpr hh)
  have hc : μ.colLen j ≤ i := by
    by_contra! hh
    exact h (YoungDiagram.mem_iff_lt_colLen.mpr hh)
  unfold colPosition rowPosition
  omega

end TableauFleet
