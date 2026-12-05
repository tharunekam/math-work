import CyclicChordRecurrence
import RegularChordCounts

namespace Erdos132.RegularOrderedBounds

open Finset Erdos132.OrderedChordMismatch Erdos132.CyclicChordRecurrence
open Erdos132.RegularChordOrder
open scoped Classical

noncomputable def pitch (n : ℕ) : ℝ := 2*Real.pi/(n:ℝ)

theorem pitch_ne {n : ℕ} (hn : 2 ≤ n) : Real.cos (pitch n) ≠ 1 := by
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have positive : 0 < pitch n := div_pos (mul_pos (by norm_num) Real.pi_pos) pos
  have small : pitch n ≤ Real.pi := by
    apply (div_le_iff₀ pos).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr n2) Real.pi_pos.le]
  have less := Real.strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show pitch n ∈ Set.Icc 0 Real.pi from ⟨positive.le,small⟩) positive
  simpa using less.ne

private theorem chord_sample (n p : ℕ) (r s : ℝ) (j : ℕ) :
    sqChord n p r s j = sample (r^2+s^2) (2*r*s) ((p:ℝ)*Real.pi/(n:ℝ)) (pitch n) j := by
  have e : angle n p j = (p:ℝ)*Real.pi/(n:ℝ)+(j:ℝ)*pitch n := by
    unfold angle pitch
    push_cast
    ring
  simp only [sqChord,sample,e]

theorem cross_cadence (n p : ℕ) (r s : ℝ) :
    Cadence (Real.cos (pitch n)) (r^2+s^2) (crossList n p r s) := by
  simpa only [crossList,chord_sample,Nat.zero_add] using
    sample_cadence (r^2+s^2) (2*r*s) ((p:ℝ)*Real.pi/(n:ℝ)) (pitch n) 0 (count n p)

theorem internal_cadence (n : ℕ) (r : ℝ) :
    Cadence (Real.cos (pitch n)) (r^2+r^2) (internalList n r) := by
  simpa only [internalList,chord_sample,Nat.add_comm 1] using
    sample_cadence (r^2+r^2) (2*r*r) ((0:ℝ)*Real.pi/(n:ℝ)) (pitch n) 1 (n/2)

private theorem sorted_internal {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r) :
    (internalSpectrum n r).sort = internalList n r := by
  rw [←internal_list_spectrum hn r]
  exact (internal_sorted (by omega) hr).sortedLT.sort_toFinset

private theorem sorted_cross {n p : ℕ} {r s : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1)
    (hr : 0 < r) (hs : 0 < s) : (crossSpectrum n p r s).sort = crossList n p r s := by
  rw [←cross_list_spectrum hn hp r s]
  exact (cross_sorted (by omega) hp hr hs).sortedLT.sort_toFinset

private theorem unequal_squares {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (rs : r ≠ s) : r^2 ≠ s^2 := by
  intro eq
  have product : (r-s)*(r+s) = 0 := by nlinarith only [eq]
  exact rs (sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (add_pos hr hs).ne'))

/-- An arbitrary aligned cross spectrum and the larger polygon's internal
spectrum cannot agree for three consecutive values in the merged order. -/
theorem internal_cross {n p : ℕ} {r s : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (rs : r ≠ s) :
    let X := internalSpectrum n r
    let Y := crossSpectrum n p r s
    X.card+Y.card ≤ 5*((X \ Y) ∪ (Y \ X)).card+4 := by
  apply finset_mismatch (h := Real.cos (pitch n)) (a := r^2+r^2) (b := r^2+s^2)
  · rw [sorted_internal hn hr]; exact internal_cadence n r
  · rw [sorted_cross hn hp hr hs]; exact cross_cadence n p r s
  · exact pitch_ne hn
  · intro e
    exact unequal_squares hr hs rs (by linarith)

/-- Internal squared spectra at two unequal radii also separate for every
common polygon order, independently of the relative rotation. -/
theorem internal_internal {n : ℕ} {r s : ℝ} (hn : 2 ≤ n)
    (hr : 0 < r) (hs : 0 < s) (rs : r ≠ s) :
    let X := internalSpectrum n r
    let Y := internalSpectrum n s
    X.card+Y.card ≤ 5*((X \ Y) ∪ (Y \ X)).card+4 := by
  apply finset_mismatch (h := Real.cos (pitch n)) (a := r^2+r^2) (b := s^2+s^2)
  · rw [sorted_internal hn hr]; exact internal_cadence n r
  · rw [sorted_internal hn hs]; exact internal_cadence n s
  · exact pitch_ne hn
  · intro e
    exact unequal_squares hr hs rs (by linarith)

theorem disjoint_sides (X Y : Finset ℝ) : Disjoint (X \ Y) (Y \ X) :=
  disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)

theorem twice_union (X Y : Finset ℝ) :
    2*(X ∪ Y).card = X.card+Y.card+((X \ Y) ∪ (Y \ X)).card := by
  rw [card_union_of_disjoint (disjoint_sides X Y)]
  have hx := card_sdiff_add_card X Y
  have hy := card_sdiff_add_card Y X
  rw [Finset.union_comm Y X] at hy
  omega

end Erdos132.RegularOrderedBounds
#print axioms Erdos132.RegularOrderedBounds.cross_cadence
#print axioms Erdos132.RegularOrderedBounds.internal_cadence
#print axioms Erdos132.RegularOrderedBounds.internal_cross
#print axioms Erdos132.RegularOrderedBounds.internal_internal
#print axioms Erdos132.RegularOrderedBounds.twice_union
