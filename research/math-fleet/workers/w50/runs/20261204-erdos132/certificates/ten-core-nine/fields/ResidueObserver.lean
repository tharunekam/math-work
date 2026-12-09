import Mathlib

namespace Erdos132.ResidueObserver

/-- Selecting one of the two roots by its residue is sound even for a function
defined only on the roots under consideration. A repeated root needs no separation. -/
theorem selectedSquareRoot {F G : Type*} [Field F] (residue : F → G)
    {x y : F} (hsquare : x ^ 2 = y ^ 2) (himage : residue x = residue y)
    (hseparate : residue (-y) ≠ residue y ∨ y = 0) : x = y := by
  have hprod : (x - y) * (x + y) = 0 := by
    linear_combination hsquare
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · have hneg : x = -y := by linear_combination h
    rcases hseparate with hsep | hy
    · exact False.elim (hsep (by simpa only [hneg] using himage))
    · simpa [hy] using hneg

/-- An affine equality at the chosen square root follows from its exact norm
identity and a separated reduction of the proposed root. -/
theorem affineAtSelectedRoot {F G : Type*} [Field F] (residue : F → G)
    (a b t H : F) (hb : b ≠ 0) (ht : t ^ 2 = H) (hnorm : a ^ 2 = b ^ 2 * H)
    (himage : residue t = residue (-a / b))
    (hseparate : residue (-(-a / b)) ≠ residue (-a / b) ∨ -a / b = 0) :
    a + b * t = 0 := by
  have hsquare : t ^ 2 = (-a / b) ^ 2 := by
    rw [div_pow, neg_sq]
    apply (eq_div_iff (pow_ne_zero 2 hb)).2
    rw [ht, hnorm]
    ring
  have hroot := selectedSquareRoot residue hsquare himage hseparate
  rw [hroot]
  field_simp

def occurrences {α : Type*} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | a :: w => if a = x then occurrences x w + 1 else occurrences x w

/-- Mapping the labels of an entire pair list can only increase the
multiplicity of the image of a specified label. -/
theorem occurrences_le_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (x : α) (w : List α) :
    occurrences x w ≤ occurrences (f x) (w.map f) := by
  induction w with
  | nil => simp [occurrences]
  | cons a w ih =>
    by_cases h : a = x
    · subst a
      simpa only [List.map_cons, occurrences, if_pos rfl] using Nat.succ_le_succ ih
    · by_cases q : f a = f x
      · simpa only [List.map_cons, occurrences, if_neg h, if_pos q] using Nat.le.step ih
      · simpa only [List.map_cons, occurrences, if_neg h, if_neg q] using ih

/-- Two rare image labels give two different rare labels in the source.
The list has one entry per unordered pair of distinct original sites. -/
theorem pullBackTwoRare {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (w : List α) (n : Nat) (a b : β) (hab : a ≠ b)
    (ha : a ∈ w.map f) (hb : b ∈ w.map f)
    (hfa : occurrences a (w.map f) ≤ n) (hfb : occurrences b (w.map f) ≤ n) :
    ∃ x y : α, x ≠ y ∧ x ∈ w ∧ y ∈ w ∧ occurrences x w ≤ n ∧ occurrences y w ≤ n := by
  obtain ⟨x, hx, ex⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, ey⟩ := List.mem_map.mp hb
  refine ⟨x, y, ?_, hx, hy, ?_, ?_⟩
  · intro h
    exact hab (ex.symm.trans ((congrArg f h).trans ey))
  · exact (occurrences_le_image f x w).trans (by simpa only [ex] using hfa)
  · exact (occurrences_le_image f y w).trans (by simpa only [ey] using hfb)

#print axioms selectedSquareRoot
#print axioms affineAtSelectedRoot
#print axioms occurrences_le_image
#print axioms pullBackTwoRare
end Erdos132.ResidueObserver
