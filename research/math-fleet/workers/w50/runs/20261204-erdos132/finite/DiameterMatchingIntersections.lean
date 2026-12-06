import DiameterMatchingCrossings
import Mathlib.Analysis.Convex.Segment

namespace Erdos132.DiameterMatchingCrossings

open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

private theorem parameter {x y : ℝ} (opposite : x*y < 0) :
    x-y ≠ 0 ∧ 0 < x/(x-y) ∧ x/(x-y) < 1 := by
  rcases mul_neg_iff.mp opposite with ⟨hx,hy⟩|⟨hx,hy⟩
  · have den : 0 < x-y := sub_pos.mpr (hy.trans hx)
    exact ⟨den.ne',div_pos hx den,(div_lt_iff₀ den).mpr (by linarith only [hy])⟩
  · have den : x-y < 0 := sub_neg.mpr (hx.trans hy)
    refine ⟨den.ne,div_pos_of_neg_of_neg hx den,?_⟩
    by_contra! high
    have bad := mul_le_mul_of_nonpos_right high den.le
    rw [div_mul_cancel₀ _ den.ne,one_mul] at bad
    linarith only [bad,hy]

private theorem interpolate (a b p q : Plane) (t : ℝ) :
    side a b (p+t • (q-p)) = side a b p + t*(side a b q-side a b p) := by
  change (b 0-a 0)*(p 1+t*(q 1-p 1)-a 1) -
    (b 1-a 1)*(p 0+t*(q 0-p 0)-a 0) = _
  unfold side
  ring

/-- Opposite endpoint signs on both base lines give a unique intersection
in the interiors of the two segments, including collinear-subset degeneracies elsewhere. -/
theorem proper_intersection {a b p q : Plane}
    (one : side a b p*side a b q < 0) (two : side p q a*side p q b < 0) :
    ∃! z : Plane, z ∈ openSegment ℝ a b ∧ z ∈ openSegment ℝ p q := by
  let s := side p q a/(side p q a-side p q b)
  let t := side a b p/(side a b p-side a b q)
  obtain ⟨d1,t0,t1⟩ := parameter one
  obtain ⟨d2,s0,s1⟩ := parameter two
  have coordinates : a+s • (b-a) = p+t • (q-p) := by
    ext i
    change a i+s*(b i-a i) = p i+t*(q i-p i)
    dsimp only [s,t]
    field_simp [d1,d2]
    fin_cases i <;> simp only [side] <;> ring
  refine ⟨a+s • (b-a),⟨?_,?_⟩,?_⟩
  · rw [openSegment_eq_image']
    exact ⟨s,⟨s0,s1⟩,rfl⟩
  · rw [coordinates,openSegment_eq_image']
    exact ⟨t,⟨t0,t1⟩,rfl⟩
  · rintro z ⟨first,second⟩
    rw [openSegment_eq_image'] at first second
    obtain ⟨v,_,first⟩ := first
    obtain ⟨w,_,second⟩ := second
    have onLine : side a b z=0 := by
      rw [←first,interpolate]
      have l : side a b a=0 := by simp [side]
      have r : side a b b=0 := by unfold side; ring
      simp [l,r]
    rw [←second,interpolate] at onLine
    have coeff : w=t := by
      apply (eq_div_iff d1).mpr
      linear_combination -onLine
    rw [←second,coeff,←coordinates]

/-- All six pairs of the matched diameters meet in their open segments. -/
theorem critical_intersections {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2)
    (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6) :
    ∃ D : ℝ, 0 < D ∧ pairMultiplicity A D=4 ∧ ∃ g : (Fin 4 × Bool) ↪ Plane,
      (∀ e, g e∈A) ∧ (∀ i, dist (g (i,false)) (g (i,true))=D) ∧
      ∀ i j : Fin 4, i≠j → ∃! z : Plane,
        z ∈ openSegment ℝ (g (i,false)) (g (i,true)) ∧
        z ∈ openSegment ℝ (g (j,false)) (g (j,true)) := by
  obtain ⟨D,pos,count,g,inside,pairs,cross⟩ := critical size levels few noTen
  exact ⟨D,pos,count,g,inside,pairs,fun i j ne => proper_intersection (cross i j ne) (cross j i ne.symm)⟩

end Erdos132.DiameterMatchingCrossings
#print axioms Erdos132.DiameterMatchingCrossings.proper_intersection
#print axioms Erdos132.DiameterMatchingCrossings.critical_intersections
