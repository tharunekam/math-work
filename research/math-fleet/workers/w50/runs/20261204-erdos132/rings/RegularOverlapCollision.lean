import RegularFirstCollision

namespace Erdos132.RegularFirstCollision

open Finset
open Erdos132.RegularChordOrder (sqChord count crossSpectrum internalSpectrum cross_image internal_image)
open Erdos132.RegularCyclotomicCosine (zeta)
open Erdos132.PolygonResiduePairs (firstCos firstConstant)
open Erdos132.SmallRingWitnessData (Witness)

/-- Choose both sorted indices from the same overlap, without changing
the alignment parity p or the order of the fixed polygon. -/
theorem overlap_indices {n s p : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hp : p ≤ 1)
    (R S F : ℝ) (overlap : ¬Disjoint (crossSpectrum n p R S) (internalSpectrum s F)) :
    ∃ j : Fin (count n p), ∃ i : Fin (s/2),
      sqChord n p R S j.val = sqChord s 0 F F (i.val+1) := by
  obtain ⟨d,hd,hf⟩ := Finset.not_disjoint_iff.mp overlap
  rw [cross_image hn hp] at hd
  rw [internal_image hs] at hf
  obtain ⟨j,_,ej⟩ := mem_image.mp hd
  obtain ⟨i,_,ei⟩ := mem_image.mp hf
  exact ⟨j,i,ej.trans ei.symm⟩

private theorem scale_square (n p : ℕ) (c a b : ℝ) (k : ℕ) :
    sqChord n p (c*a) (c*b) k = c^2*sqChord n p a b k := by
  unfold sqChord
  ring

theorem normalize_right {n p s j k : ℕ} {R S : ℝ} (nz : S ≠ 0)
    (h : sqChord n p R S j = sqChord s 0 S S k) :
    sqChord n p (R/S) 1 j = sqChord s 0 1 1 k := by
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  have factor : S*(R/S) = R := by field_simp [nz]
  calc
    S^2*sqChord n p (R/S) 1 j = sqChord n p R S j := by
      rw [←scale_square,factor,mul_one]
    _ = sqChord s 0 S S k := h
    _ = S^2*sqChord s 0 1 1 k := by rw [←scale_square,mul_one]

theorem normalize_left {n p s j k : ℕ} {R S : ℝ} (nz : R ≠ 0)
    (h : sqChord n p R S j = sqChord s 0 R R k) :
    sqChord n p (S/R) 1 j = sqChord s 0 1 1 k :=
  normalize_right nz ((sqChord_comm n p S R j).trans h)

theorem right_overlap {n s p : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hp : p ≤ 1)
    (R S : ℝ) (nz : S ≠ 0) (overlap : ¬Disjoint (crossSpectrum n p R S) (internalSpectrum s S)) :
    ∃ j : Fin (count n p), ∃ i : Fin (s/2),
      sqChord n p (R/S) 1 j.val = sqChord s 0 1 1 (i.val+1) := by
  obtain ⟨j,i,h⟩ := overlap_indices hn hs hp R S S overlap
  exact ⟨j,i,normalize_right nz h⟩

theorem left_overlap {n s p : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) (hp : p ≤ 1)
    (R S : ℝ) (nz : R ≠ 0) (overlap : ¬Disjoint (crossSpectrum n p R S) (internalSpectrum s R)) :
    ∃ j : Fin (count n p), ∃ i : Fin (s/2),
      sqChord n p (S/R) 1 j.val = sqChord s 0 1 1 (i.val+1) := by
  obtain ⟨j,i,h⟩ := overlap_indices hn hs hp R S R overlap
  exact ⟨j,i,normalize_left nz h⟩

/-- Attach a record whose three stored indices match the chosen collision.
The witness table can supply that record after the geometric row selection. -/
theorem first_quadratic_at_rows {n s p : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hp : p ≤ 1) (hsn : s ∣ n) (r : ℝ) (j : Fin (count n p)) (i : Fin (s/2))
    (h : sqChord n p r 1 j.val = sqChord s 0 1 1 (i.val+1)) (w : Witness)
    (fixed : w.fixedOrder=s) (cross : w.crossIndex=j.val) (internal : w.internalIndex=i.val) :
    (r:ℂ)^2-(firstCos n p w).value (zeta n)*(r:ℂ)+(firstConstant n w).value (zeta n)=0 := by
  have hj := j.isLt
  have hi := i.isLt
  unfold count at hj
  apply first_quadratic_of_collision w hn hp (by simpa only [fixed] using hs)
    (by simpa only [fixed] using hsn)
    (by rw [cross]; omega) (by rw [internal,fixed]; omega) r
  simpa only [fixed,cross,internal] using h

/-- The three excluded complex ratios from certified_rows follow from
positive unequal physical radii. -/
theorem ratio_conditions {R S : ℝ} (hr : 0<R) (hs : 0<S) (ne : R ≠ S) :
    ((R/S : ℝ):ℂ) ≠ 0 ∧ ((R/S : ℝ):ℂ) ≠ 1 ∧ ((R/S : ℝ):ℂ) ≠ -1 := by
  have positive := div_pos hr hs
  have nonunit : R/S ≠ 1 := by
    intro eq
    apply ne
    have same := (div_eq_iff hs.ne').mp eq
    simpa only [one_mul] using same
  have nonnegative : R/S ≠ -1 := by linarith
  exact ⟨by exact_mod_cast positive.ne',by exact_mod_cast nonunit,by exact_mod_cast nonnegative⟩

end Erdos132.RegularFirstCollision

#print axioms Erdos132.RegularFirstCollision.overlap_indices
#print axioms Erdos132.RegularFirstCollision.normalize_right
#print axioms Erdos132.RegularFirstCollision.normalize_left
#print axioms Erdos132.RegularFirstCollision.right_overlap
#print axioms Erdos132.RegularFirstCollision.left_overlap
#print axioms Erdos132.RegularFirstCollision.first_quadratic_at_rows
#print axioms Erdos132.RegularFirstCollision.ratio_conditions
