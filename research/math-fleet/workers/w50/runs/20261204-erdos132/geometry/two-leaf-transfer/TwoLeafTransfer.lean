import PlanarGram
import Mathlib.Tactic

namespace Erdos132.TwoLeafTransfer

open Erdos132.PlanarGram

/-- The two leaves and the two end points of the equilateral unit arc. -/
structure Frame (lo hi top bot : Plane) (a u v : ℝ) : Prop where
  loX : lo 0 = u
  loY : lo 1 = -v
  hiX : hi 0 = u
  hiY : hi 1 = v
  topX : top 0 = a
  topY : top 1 = 1/2
  botX : bot 0 = a
  botY : bot 1 = -(1/2)
  toRight : a < u
  positive : 0 < v
  diagonal : sqDist lo top = 1

/-- Chord lengths at the reference angle t₀, written without inverse trigonometry. -/
theorem reflected_reference_chords {leaf bottom ref : Plane} {a b z : ℝ}
    (frame : a^2+(1/2 : ℝ)^2=1) (unit : b^2+z^2=1)
    (ux : leaf 0=a+b) (uy : leaf 1=1/2-z)
    (px : bottom 0=a) (py : bottom 1=-(1/2))
    (tx : ref 0=a*z+b/2) (ty : ref 1=a*b-z/2) :
    sqDist leaf bottom=2-2*z ∧ sqDist leaf ref=2-2*z ∧ sqDist bottom ref=2-2*z := by
  have rt : (a*z+b/2)^2+(a*b-z/2)^2=1 := by
    calc (a*z+b/2)^2+(a*b-z/2)^2 = (a^2+(1/2 : ℝ)^2)*(b^2+z^2) := by ring
         _ = 1 := by rw [frame,unit,one_mul]
  have az : (a^2+(1/2 : ℝ)^2)*z=z := by rw [frame,one_mul]
  simp only [sqDist_coords,ux,uy,px,py,tx,ty]
  constructor
  · nlinarith only [unit]
  · constructor <;> nlinarith only [rt,az,frame,unit]

/-- The two different chords from a lower leaf differ in square by twice its ordinate. -/
theorem inner_chord {lo hi top bot : Plane} {a u v : ℝ} (f : Frame lo hi top bot a u v) :
    sqDist lo bot = 1-2*v := by
  have h := f.diagonal
  simp only [sqDist_coords,f.loX,f.loY,f.topX,f.topY] at h
  simp only [sqDist_coords,f.loX,f.loY,f.botX,f.botY]
  nlinarith only [h]

/-- A strictly left point touching the lower leaf must be on the symmetry axis,
provided its distance from the upper leaf avoids the open third-distance gap. -/
theorem left_contact_on_axis {lo hi top bot p : Plane} {a u v : ℝ}
    (f : Frame lo hi top bot a u v) (left : p 0<a) (contact : sqDist p lo=1)
    (gap : sqDist p hi ≤ sqDist lo bot ∨ sqDist p hi=1) :
    p 1=0 ∧ sqDist p hi=1 := by
  have botChord := inner_chord f
  rw [botChord] at gap
  have upper : sqDist p hi≤1 := by
    rcases gap with h | h
    · linarith only [h,f.positive]
    · exact h.le
  have refLine := f.diagonal
  have lowerLine := contact
  have upperLine := upper
  simp only [sqDist_coords,f.loX,f.loY,f.topX,f.topY] at refLine
  simp only [sqDist_coords,f.loX,f.loY] at lowerLine
  simp only [sqDist_coords,f.hiX,f.hiY] at upperLine
  have ordinate : 0≤p 1 := by
    by_contra! neg
    have prod := mul_neg_of_pos_of_neg f.positive neg
    nlinarith only [lowerLine,upperLine,prod]
  have xdiff : (u-a)^2 < (u-p 0)^2 := by
    have pos := mul_pos (sub_pos.mpr left) (show 0<2*u-a-p 0 by linarith only [left,f.toRight])
    nlinarith only [pos]
  have below : p 1 < 1/2 := by
    by_contra! above
    have factor := mul_nonneg (sub_nonneg.mpr above)
      (show 0≤p 1+1/2+2*v by linarith only [ordinate,f.positive])
    nlinarith only [factor,xdiff,lowerLine,refLine]
  have onAxis : p 1=0 := by
    by_contra neq
    have ypos : 0<p 1 := lt_of_le_of_ne ordinate (Ne.symm neq)
    rcases gap with small | equal
    · simp only [sqDist_coords,f.hiX,f.hiY] at small
      have positive := mul_pos f.positive (sub_pos.mpr below)
      nlinarith only [small,lowerLine,positive]
    · simp only [sqDist_coords,f.hiX,f.hiY] at equal
      have positive := mul_pos f.positive ypos
      nlinarith only [equal,lowerLine,positive]
  refine ⟨onAxis,?_⟩
  simp only [sqDist_coords,f.hiX,f.hiY,onAxis]
  rw [onAxis] at lowerLine
  nlinarith only [lowerLine]

/-- The left branch of the two equal circles contains at most one allowed contact. -/
theorem left_contact_unique {lo hi top bot p q : Plane} {a u v : ℝ}
    (f : Frame lo hi top bot a u v) (pl : p 0<a) (ql : q 0<a)
    (pc : sqDist p lo=1) (qc : sqDist q lo=1)
    (pg : sqDist p hi ≤ sqDist lo bot ∨ sqDist p hi=1)
    (qg : sqDist q hi ≤ sqDist lo bot ∨ sqDist q hi=1) : p=q := by
  have py := (left_contact_on_axis f pl pc pg).1
  have qy := (left_contact_on_axis f ql qc qg).1
  simp only [sqDist_coords,f.loX,f.loY,py] at pc
  simp only [sqDist_coords,f.loX,f.loY,qy] at qc
  have prod : (p 0-q 0)*(p 0+q 0-2*u)=0 := by nlinarith only [pc,qc]
  have sign : p 0+q 0-2*u<0 := by linarith only [pl,ql,f.toRight]
  have px : p 0=q 0 := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right sign.ne)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact px
  · exact py.trans qy.symm

end Erdos132.TwoLeafTransfer

#print axioms Erdos132.TwoLeafTransfer.reflected_reference_chords
#print axioms Erdos132.TwoLeafTransfer.inner_chord
#print axioms Erdos132.TwoLeafTransfer.left_contact_on_axis
#print axioms Erdos132.TwoLeafTransfer.left_contact_unique
