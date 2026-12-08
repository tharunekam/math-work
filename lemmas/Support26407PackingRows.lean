prelude
import Support26407DirectMasks
import Support26407PackingTable

namespace Support26407PackingRows
open Support26407DirectMasks Support26407PackingMass Force8191Euler

private theorem zero_excluded (a : Arm) (m : Nat) (h : m < 2^(names a).length)
    (zero : upper a m = 0) : m ∈ rows a .euler ∨ m ∈ rows a .supplier := by
  have mem : m ∈ (List.range (2^(names a).length)).filter (fun n => decide (upper a n = 0)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr h, decide_eq_true zero⟩
  cases a with
  | x =>
    rw [x_euler, x_supplier]
    have checked : ((List.range (2^(names .x).length)).filter
        (fun n => decide (upper .x n = 0))).all (fun q => decide
          (q ∈ [3,5,6,7,11,14,15,19,21,22,23,27,30,31] ∨ q ∈ [8,9,12,13,24,25,28,29])) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked m mem)
  | y =>
    rw [y_euler, y_supplier]
    have checked : ((List.range (2^(names .y).length)).filter
        (fun n => decide (upper .y n = 0))).all (fun q => decide
          (q ∈ [15,31,47,55,59,61,62,63] ∨ q ∈ [])) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked m mem)

theorem upper_pos_of_remaining (a : Arm) (m : Nat) (hm : m ∈ rows a .remaining) :
    0 < upper a m := by
  have hmem := List.mem_filter.mp hm
  have hclass : classify a m = .remaining := of_decide_eq_true hmem.2
  have nonzero : upper a m ≠ 0 := by
    intro z
    rcases zero_excluded a m (List.mem_range.mp hmem.1) z with he | hs
    · have v : classify a m = .euler := of_decide_eq_true (List.mem_filter.mp he).2
      rw [hclass] at v
      contradiction
    · have v : classify a m = .supplier := of_decide_eq_true (List.mem_filter.mp hs).2
      rw [hclass] at v
      contradiction
  exact Nat.pos_of_ne_zero nonzero

/-- All direct-admissible masks outside the nine candidates have a strict
arithmetic deficit. This theorem itself has no outside-mass assumption. -/
theorem deficit_or_candidate (a : Arm) (m : Nat) (hm : m ∈ rows a .remaining) :
    short a m = true ∨ m ∈ candidates a := by
  have hmem := List.mem_filter.mp hm
  have nonzero := upper_pos_of_remaining a m hm
  cases hs : short a m with
  | true => exact Or.inl rfl
  | false =>
    right
    have incline : m ∈ survivors a := List.mem_filter.mpr ⟨hmem.1, by
      simp [hs, nonzero]⟩
    cases a with
    | x => rwa [x_survivors] at incline
    | y => rwa [y_survivors] at incline

/-- The actual support partition and costs can use any positive common
denominator. The external arithmetic needed to charge each chain is explicit. -/
theorem candidates_of_mass (a : Arm) (m : Nat) (hm : m ∈ rows a .remaining)
    {u v D : Nat} (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (V outside : List Nat) (positive : ∀ p ∈ V, 0 < p)
    (partition : V.Perm (core a m ++ outside)) (hD : 0 < D) (cost : Nat → Nat)
    (cover : ∀ p ∈ outside, L * D ≤ p * cost p)
    (total : mass cost outside ≤ upper a m * D)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod) : m ∈ candidates a := by
  rcases deficit_or_candidate a m hm with deficit | survivor
  · exact False.elim (exclude hu hv V (core a m) outside positive partition hD cost cover total
        (of_decide_eq_true deficit) balance)
  · exact survivor

#print axioms deficit_or_candidate
#print axioms candidates_of_mass
end Support26407PackingRows
