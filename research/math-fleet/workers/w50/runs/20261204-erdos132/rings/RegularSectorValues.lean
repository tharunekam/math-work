import RegularChordExpression
import PolygonResiduePairs

namespace Erdos132.RegularSectorValues

open Erdos132.RegularChordOrder (sqChord)
open Erdos132.RegularFoldWeights (foldExponent foldIndex folded_exponent_eq)
open Erdos132.RegularCyclotomicCosine (zeta)
open Erdos132.PolygonResiduePairs (Sector fixedSector variableSector crossSector chord)
open Erdos132.RegularChordExpression (doubledCosine)

theorem exponent_at_row {n p k : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (row : 2*k+p ≤ n) :
    foldExponent n p k = 2*k+p := by
  rw [folded_exponent_eq hp (by omega : k<n)]
  unfold foldIndex
  rw [Nat.min_eq_left (by omega : k ≤ n-(k+p))]

private theorem internal_expression {n s k : ℕ} (hs : 2 ≤ s) (hn : 0<n) (hsn : s∣n)
    (row : 2*k ≤ s) :
    (chord (2*n) (2*k*(n/s))).value (zeta n) = ((sqChord s 0 1 1 k : ℝ):ℂ) := by
  have h := Erdos132.RegularChordExpression.inner_term_at_outer_root (n := n) (m := s) (k := k)
    hs hn hsn (by omega)
  have e : foldExponent s 0 k = 2*k := by
    simpa only [Nat.add_zero] using exponent_at_row (n := s) (p := 0) (k := k) hs (by decide) (by omega)
  rw [e,Nat.mul_comm (n/s) (2*k)] at h
  exact h.symm

theorem fixed_sector_value {n s k : ℕ} (hs : 2 ≤ s) (hn : 0<n) (hsn : s∣n)
    (row : 2*k ≤ s) (r : ℝ) :
    (fixedSector n s k).magnitude (zeta n) (r:ℂ) = ((sqChord s 0 1 1 k : ℝ):ℂ) := by
  change ((0:ℤ):ℂ)*(r:ℂ)^2+((0:ℤ):ℂ)*(r:ℂ)+(chord (2*n) (2*k*(n/s))).value (zeta n) = _
  simp only [Int.cast_zero,zero_mul,zero_add]
  exact internal_expression hs hn hsn row

theorem variable_sector_value {n s k : ℕ} (hs : 2 ≤ s) (hn : 0<n) (hsn : s∣n)
    (row : 2*k ≤ s) (r : ℝ) :
    (variableSector n s k).magnitude (zeta n) (r:ℂ) = ((sqChord s 0 r r k : ℝ):ℂ) := by
  change (chord (2*n) (2*k*(n/s))).value (zeta n)*(r:ℂ)^2+((0:ℤ):ℂ)*(r:ℂ)+((0:ℤ):ℂ) = _
  simp only [Int.cast_zero,zero_mul,add_zero]
  rw [internal_expression hs hn hsn row]
  unfold sqChord
  push_cast
  ring

theorem cross_sector_value {n m p j : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (row : 2*j+p ≤ n) (r : ℝ) :
    (crossSector n m p j).magnitude (zeta n) (r:ℂ) = ((sqChord n p r 1 j : ℝ):ℂ) := by
  have h := Erdos132.RegularChordExpression.cross_term (n := n) (p := p) (k := j) hn hp
    (by omega) r 1
  rw [exponent_at_row hn hp row] at h
  change ((1:ℤ):ℂ)*(r:ℂ)^2+(((0:ℤ):ℂ)-(doubledCosine n (2*j+p)).value (zeta n))*(r:ℂ)+((1:ℤ):ℂ) = _
  simp only [Int.cast_zero,Int.cast_one]
  rw [h]
  push_cast
  ring

theorem cross_sector_value_swapped {n m p j : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1)
    (row : 2*j+p ≤ n) (r : ℝ) :
    (crossSector n m p j).magnitude (zeta n) (r:ℂ) = ((sqChord n p 1 r j : ℝ):ℂ) := by
  rw [cross_sector_value hn hp row r]
  unfold sqChord
  push_cast
  ring

end Erdos132.RegularSectorValues

#print axioms Erdos132.RegularSectorValues.exponent_at_row
#print axioms Erdos132.RegularSectorValues.fixed_sector_value
#print axioms Erdos132.RegularSectorValues.variable_sector_value
#print axioms Erdos132.RegularSectorValues.cross_sector_value
#print axioms Erdos132.RegularSectorValues.cross_sector_value_swapped
