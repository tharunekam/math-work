import PatternPrefixLReview

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294
open Packing35.PatternPrefixLReview

namespace Packing35.PatternTransposePairSliceReview

private abbrev AdjRow := ℕ × ℕ × ℕ × ℕ

private abbrev rowTile (r : AdjRow) : Tile :=
  {decode r.2.1, decode r.2.2.1, decode r.2.2.2}

private abbrev inRow (p : Cell) (r : AdjRow) : Prop :=
  p = decode r.2.1 ∨ p = decode r.2.2.1 ∨ p = decode r.2.2.2

private abbrev swapped (code : ℕ) : Cell :=
  PhysicalSymmetryReview.transposeCell (decode code)

private abbrev sendsInto (a b : AdjRow) : Prop :=
  inRow (swapped a.2.1) b ∧ inRow (swapped a.2.2.1) b ∧ inRow (swapped a.2.2.2) b

private abbrev adjacentSpec (a b : AdjRow) : Prop :=
  sendsInto a b ∧ sendsInto b a

private def pairsOK : List AdjRow → Bool
  | [] => true
  | [_] => false
  | a :: b :: rest => decide (adjacentSpec a b) && pairsOK rest

private theorem pairsOK_at (k : ℕ) :
    ∀ (xs : List AdjRow) (small : 2*k+1 < xs.length), pairsOK xs = true →
      adjacentSpec (xs[2*k]'(by omega)) (xs[2*k+1]'small) := by
  induction k with
  | zero =>
      intro xs small checked
      cases xs with
      | nil => simp at small
      | cons a rest =>
          cases rest with
          | nil => simp at small
          | cons b rest =>
              have yes : decide (adjacentSpec a b) = true :=
                (Bool.and_eq_true_iff.mp checked).1
              exact of_decide_eq_true yes
  | succ k ih =>
      intro xs small checked
      cases xs with
      | nil => simp at small
      | cons a rest =>
          cases rest with
          | nil =>
              simp only [List.length_cons, List.length_nil] at small
              omega
          | cons b rest =>
              have tail : pairsOK rest = true := (Bool.and_eq_true_iff.mp checked).2
              have bound : 2*k+1 < rest.length := by
                simp only [List.length_cons] at small
                omega
              have even : 2 * k.succ = (2*k).succ.succ := by omega
              have odd : 2 * k.succ + 1 = (2*k+1).succ.succ := by omega
              have takeEven :
                  (a :: b :: rest)[2 * k.succ]'(by omega) = rest[2*k]'(by omega) := by
                simp only [even, List.getElem_cons_succ]
              have takeOdd :
                  (a :: b :: rest)[2 * k.succ + 1]'small = rest[2*k+1]'bound := by
                simp only [odd, List.getElem_cons_succ]
              simpa only [takeEven, takeOdd] using ih rest bound tail

private theorem pairsOK_array (rows : Array AdjRow) (checked : pairsOK rows.toList = true)
    (k : ℕ) (small : 2*k+1 < rows.size) :
    adjacentSpec (rows[2*k]!) (rows[2*k+1]!) := by
  have bound : 2*k+1 < rows.toList.length := by simpa only [Array.length_toList] using small
  rw [getElem!_pos rows (2*k) (by omega), getElem!_pos rows (2*k+1) small]
  simpa only [Array.getElem_toList] using pairsOK_at k rows.toList bound checked

private theorem catalog_pairs_checked : pairsOK catalogRows.toList = true := by decide +kernel

private theorem factsForRow (i : PatternIndex) :
    adjacentSpec (row i) (row (transposeIndex i)) := by
  let k := i.val / 2
  have hi := i.isLt
  have bound : 2*k+1 < catalogRows.size := by
    rw [catalogRows_size]
    dsimp only [k]
    omega
  have pair := pairsOK_array catalogRows catalog_pairs_checked k bound
  have lookup (j : PatternIndex) (n : ℕ) (same : j.val = n) :
      row j = catalogRows[n]! :=
    congrArg (fun t : ℕ => catalogRows[t]!) same
  by_cases even : i.val % 2 = 0
  · have left : i.val = 2*k := by dsimp only [k]; omega
    have right : (transposeIndex i).val = 2*k+1 := by
      change transposeRaw i = 2*k+1
      rw [transposeRaw_parity, if_pos even, left]
    rw [lookup i _ left, lookup (transposeIndex i) _ right]
    exact pair
  · have right : i.val = 2*k+1 := by dsimp only [k]; omega
    have left : (transposeIndex i).val = 2*k := by
      change transposeRaw i = 2*k
      rw [transposeRaw_parity, if_neg even]
      omega
    rw [lookup i _ right, lookup (transposeIndex i) _ left]
    exact ⟨pair.2, pair.1⟩

private theorem mem_rowTile (p : Cell) (r : AdjRow) : p ∈ rowTile r ↔ inRow p r := by
  simp only [rowTile, inRow, Finset.mem_insert, Finset.mem_singleton]

private theorem sends_cell {a b : AdjRow} (h : sendsInto a b) {p : Cell}
    (hp : p ∈ rowTile a) : PhysicalSymmetryReview.transposeCell p ∈ rowTile b := by
  apply (mem_rowTile _ b).mpr
  rcases (mem_rowTile p a).mp hp with hp | hp | hp
  · subst p
    exact h.1
  · subst p
    exact h.2.1
  · subst p
    exact h.2.2

private theorem row_transpose {a b : AdjRow} (go : sendsInto a b) (back : sendsInto b a) :
    PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (rowTile a) = rowTile b := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact sends_cell go hq
  · intro hp
    exact Finset.mem_image.mpr ⟨PhysicalSymmetryReview.transposeCell p, sends_cell back hp,
      PhysicalSymmetryReview.transposeCell_involutive p⟩

theorem pattern_transpose : ∀ i : PatternIndex,
    PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (pattern i) =
      pattern (transposeIndex i) := by
  intro i
  have h := factsForRow i
  exact row_transpose (a := row i) (b := row (transposeIndex i)) h.1 h.2

#check pattern_transpose

#print axioms pattern_transpose

end Packing35.PatternTransposePairSliceReview
