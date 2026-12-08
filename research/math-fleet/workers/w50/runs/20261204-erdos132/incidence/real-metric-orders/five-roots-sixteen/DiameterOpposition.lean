module

public import PlanarGram
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

public section
namespace Erdos132.DiameterOpposition

open Erdos132.PlanarGram

/-- Squared cross-distances a,b,c,d in row-major order between two equal segments. -/
@[expose] def crossGram (L a b c d : ℝ) : ℝ := gramPolynomial L a b c d L

theorem crossGram_of_points (p q r s : Plane) {L : ℝ}
    (pq : sqDist p q = L) (rs : sqDist r s = L) :
    crossGram L (sqDist p r) (sqDist p s) (sqDist q r) (sqDist q s) = 0 := by
  simpa only [crossGram, pq, rs] using gram_eq_zero p q r s

private theorem deficit_gram (x y z w : ℝ) :
    let L := x+y+z+w
    crossGram L (L-x) (L-y) (L-z) (L-w) =
        6*(x+y)*(z+w)*(x+y+z+w) + 6*x*y*(x+y) + 6*z*w*(z+w) +
        2*(x*y*(z+w)+z*w*(x+y)) := by
  dsimp [crossGram, gramPolynomial]
  ring

/-- At the exceptional total 3L, Euclidean rank two prohibits two distinct
entries in each of the two rows of a bounded cross-distance matrix. -/
theorem total_ne {L a b c d : ℝ}
    (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
    (ab : a ≠ b) (cd : c ≠ d) (rank : crossGram L a b c d = 0) :
    a+b+c+d ≠ 3*L := by
  intro eq
  let x := L-a
  let y := L-b
  let z := L-c
  let w := L-d
  have hx : 0 ≤ x := sub_nonneg.mpr ha
  have hy : 0 ≤ y := sub_nonneg.mpr hb
  have hz : 0 ≤ z := sub_nonneg.mpr hc
  have hw : 0 ≤ w := sub_nonneg.mpr hd
  have hxy : 0 < x+y := by
    by_contra bad
    exact ab (by dsimp [x,y] at *; linarith)
  have hzw : 0 < z+w := by
    by_contra bad
    exact cd (by dsimp [z,w] at *; linarith)
  have hall : 0 < x+y+z+w := by linarith
  have hL : x+y+z+w=L := by dsimp [x,y,z,w]; linarith
  have e := deficit_gram x y z w
  dsimp only at e
  rw [hL] at e
  have ea : L-x=a := by dsimp [x]; ring
  have eb : L-y=b := by dsimp [y]; ring
  have ec : L-z=c := by dsimp [z]; ring
  have ed : L-w=d := by dsimp [w]; ring
  rw [ea,eb,ec,ed,rank,← hL] at e
  have p : 0 < 6*(x+y)*(z+w)*(x+y+z+w) := by positivity
  have q : 0 ≤ 6*x*y*(x+y) := by positivity
  have r : 0 ≤ 6*z*w*(z+w) := by positivity
  have t : 0 ≤ 2*(x*y*(z+w)+z*w*(x+y)) := by positivity
  linarith

theorem swap_difference (L a b c d : ℝ) :
    2*(crossGram L a b c d - crossGram L b a c d) =
    4*(3*L-(a+b+c+d))*(a-b)*(d-c) := by
  dsimp [crossGram, gramPolynomial]
  ring

/-- Swapping the two entries in just one row changes the pairing of opposite
distances.  If that row and the untouched row both have distinct values, the
two pairings cannot simultaneously be realized by bounded equal segments. -/
theorem swapped_impossible {L a b c d : ℝ}
    (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L) (hd : d ≤ L)
    (ab : a ≠ b) (cd : c ≠ d) (rank : crossGram L a b c d = 0) :
    crossGram L b a c d ≠ 0 := by
  intro swap
  have non := total_ne ha hb hc hd ab cd rank
  have rhs : 4*(3*L-(a+b+c+d))*(a-b)*(d-c) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr non.symm))
      (sub_ne_zero.mpr ab)) (sub_ne_zero.mpr cd.symm)
  apply rhs
  rw [← swap_difference, rank, swap]
  ring

end Erdos132.DiameterOpposition

#print axioms Erdos132.DiameterOpposition.crossGram_of_points
#print axioms Erdos132.DiameterOpposition.total_ne
#print axioms Erdos132.DiameterOpposition.swapped_impossible
