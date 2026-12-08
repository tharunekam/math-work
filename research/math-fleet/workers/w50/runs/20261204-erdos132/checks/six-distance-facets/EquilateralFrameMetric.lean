import ActualLengthProjection

namespace Erdos132.EquilateralFrame
open Erdos132.PlanarGram (Plane sqDist)

noncomputable def normalized (p : Nat → Plane) (s : ℝ) (i j : Nat) : ℝ :=
  sqDist (p i) (p j) / s

noncomputable def horizontal (p : Nat → Plane) (s : ℝ) (o e i : Nat) : ℝ :=
  1 + normalized p s o i - normalized p s e i

noncomputable def u (p : Nat → Plane) (s : ℝ) (o e c i : Nat) : ℝ :=
  (2 * horizontal p s o e i - horizontal p s o c i) / 3

noncomputable def v (p : Nat → Plane) (s : ℝ) (o e c i : Nat) : ℝ :=
  (2 * horizontal p s o c i - horizontal p s o e i) / 3

/-- Triangular coordinates from three measured equal squared lengths preserve
every normalized distance, including distances involving sites outside the core. -/
theorem metric (p : Nat → Plane) (s : ℝ) (o e c : Nat) (nonzero : s ≠ 0)
    (oe : sqDist (p o) (p e) = s) (oc : sqDist (p o) (p c) = s)
    (ec : sqDist (p e) (p c) = s) (i j : Nat) :
    let x := u p s o e c i - u p s o e c j
    let y := v p s o e c i - v p s o e c j
    x^2 + x*y + y^2 = normalized p s i j := by
  obtain ⟨X,Y,xo,yo,xe,ye,_,chart⟩ :=
    LengthProjection.actual_chart p o e c (by simpa only [oe] using nonzero)
  have mt (a b : Nat) := chart a b
  simp only [oe] at mt
  have d0 (a : Nat) : (X a)^2+(Y a)^2=normalized p s o a := by
    have h:=mt o a
    rw [xo,yo] at h
    unfold normalized
    linear_combination h
  have d1 (a : Nat) : (1-X a)^2+(Y a)^2=normalized p s e a := by
    have h:=mt e a
    rw [xe,ye] at h
    unfold normalized
    linear_combination h
  have oc1 : normalized p s o c=1 := by simp [normalized,oc,nonzero]
  have ec1 : normalized p s e c=1 := by simp [normalized,ec,nonzero]
  have xc : X c=1/2 := by nlinarith only [d0 c,d1 c,oc1,ec1]
  have yc : (Y c)^2=3/4 := by
    have h:=d0 c
    rw [xc,oc1] at h
    linarith only [h]
  have first (a : Nat) : horizontal p s o e a=2*X a := by
    unfold horizontal
    nlinarith only [d0 a,d1 a]
  have second (a : Nat) : horizontal p s o c a=X a+2*Y c*Y a := by
    have h : (X c-X a)^2+(Y c-Y a)^2=normalized p s c a:=mt c a
    rw [xc] at h
    unfold horizontal
    nlinarith only [d0 a,h,yc]
  dsimp only
  unfold u v
  rw [first i,first j,second i,second j]
  have measured : (X i-X j)^2+(Y i-Y j)^2=normalized p s i j := mt i j
  linear_combination measured + (4/3)*(Y i-Y j)^2*yc

end Erdos132.EquilateralFrame
#print axioms Erdos132.EquilateralFrame.metric
