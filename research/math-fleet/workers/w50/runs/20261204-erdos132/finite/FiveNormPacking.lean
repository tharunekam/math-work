import Mathlib

namespace Erdos132.FiveNormPacking

/-- Four saturated rows in a five-cycle would force a count strictly between
two consecutive multiples of sixteen. -/
private theorem four_full_impossible (a b c d e : ℕ) (ha : a ≤ 5)
    (hb : 2*b+a = 5) (hc : 2*c+b = 5) (hd : 2*d+c = 5)
    (he : 2*e+d = 5) : False := by
  have h : 16*e = 25+a := by omega
  omega

/-- Row-count form of the sharp packing of independent points in the 5 × 5
triangular torus. The inequalities count the three disjoint translates. -/
theorem seven_of_cyclic_row_bounds (a b c d e : ℕ)
    (h0 : 2*a+e ≤ 5) (h1 : 2*b+a ≤ 5) (h2 : 2*c+b ≤ 5)
    (h3 : 2*d+c ≤ 5) (h4 : 2*e+d ≤ 5) : a+b+c+d+e ≤ 7 := by
  have f0 := four_full_impossible a b c d e (by omega)
  have f1 := four_full_impossible b c d e a (by omega)
  have f2 := four_full_impossible c d e a b (by omega)
  have f3 := four_full_impossible d e a b c (by omega)
  have f4 := four_full_impossible e a b c d (by omega)
  omega

abbrev Row := Finset (ZMod 5)

def shift (s : Row) : Row := s.image (fun x => x+1)

/-- Disjointness between a row, its horizontal unit translate, and the
neighbouring row is exactly the three-direction packing condition. -/
structure Separated (s prev : Row) : Prop where
  horizontal : Disjoint s (shift s)
  vertical : Disjoint s prev
  diagonal : Disjoint (shift s) prev

private theorem row_bound {s p : Row} (h : Separated s p) :
    2*s.card+p.card ≤ 5 := by
  have hs : (shift s).card = s.card := by
    unfold shift
    exact Finset.card_image_of_injective _ (fun _ _ ha => add_right_cancel ha)
  have hd : Disjoint (s ∪ shift s) p := Finset.disjoint_union_left.mpr ⟨h.vertical, h.diagonal⟩
  have hh : ((s ∪ shift s) ∪ p).card ≤ 5 := by
    simpa using Finset.card_le_univ ((s ∪ shift s) ∪ p)
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint h.horizontal, hs] at hh
  omega

/-- An occupied subset of the anisotropic plane in an equilateral basis
omitting all three unit directions (and their negatives) has at most seven
sites. The five rows give the whole subset without overlap. -/
theorem seven_of_separated_rows (a b c d e : Row)
    (h0 : Separated a e) (h1 : Separated b a) (h2 : Separated c b)
    (h3 : Separated d c) (h4 : Separated e d) :
    a.card+b.card+c.card+d.card+e.card ≤ 7 :=
  seven_of_cyclic_row_bounds _ _ _ _ _ (row_bound h0) (row_bound h1)
    (row_bound h2) (row_bound h3) (row_bound h4)

#print axioms seven_of_cyclic_row_bounds
#print axioms seven_of_separated_rows

end Erdos132.FiveNormPacking
