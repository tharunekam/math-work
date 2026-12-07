import QuadProfile
import PlanarGram
import Mathlib

namespace Erdos132.QuadraticPalette
open Erdos132.PlanarGram
set_option maxHeartbeats 2000000

noncomputable def root : {r : ℝ // r*r=((3:ℤ):ℝ)} :=
  ⟨Real.sqrt 3,by
    change Real.sqrt 3*Real.sqrt 3=(3:ℝ)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]⟩

noncomputable def ev : K →+* ℝ := Zsqrtd.lift root

theorem ev_inj : Function.Injective ev := by
  apply Zsqrtd.lift_injective
  intro n h
  by_cases a : n ≤ -2
  · nlinarith [mul_nonneg (by omega : 0 ≤ -n-2) (by omega : 0 ≤ -n+2)]
  by_cases b : 2 ≤ n
  · nlinarith [mul_nonneg (by omega : 0 ≤ n-2) (by omega : 0 ≤ n+2)]
  have hn : -1 ≤ n := by omega
  have hn' : n ≤ 1 := by omega
  interval_cases n <;> norm_num at h

@[simp] theorem ev_low : ev low = 2-Real.sqrt 3 := by
  change ((2:ℤ):ℝ)+((-1:ℤ):ℝ)*Real.sqrt 3=_
  norm_num

@[simp] theorem ev_high : ev high = 2+Real.sqrt 3 := by
  change ((2:ℤ):ℝ)+((1:ℤ):ℝ)*Real.sqrt 3=_
  norm_num

noncomputable def scaled (x y : Plane) := 2*sqDist x y

@[simp] theorem scaled_self (x : Plane) : scaled x x=0 := by simp [scaled,sqDist]

theorem scaled_symm (x y : Plane) : scaled x y=scaled y x := by
  simp only [scaled,sqDist,dist_comm x y]

noncomputable def coord (o b x : Plane) := scaled x o+scaled o b-scaled x b
noncomputable def gram (o b c : Plane) :=
  4*scaled o b*scaled o c-(scaled o b+scaled o c-scaled b c)^2

noncomputable def wedge (o b x : Plane) :=
  (b 0-o 0)*(x 1-o 1)-(b 1-o 1)*(x 0-o 0)

theorem gram_wedge (o b x : Plane) : gram o b x = 16*(wedge o b x)^2 := by
  simp only [gram,scaled,sqDist_coords,wedge]
  ring

theorem coord_origin (o b : Plane) : coord o b o=0 := by simp [coord]

theorem full_identity (o b c x y : Plane) :
    scaled o c*(coord o b x-coord o b y)^2 -
      (scaled o b+scaled o c-scaled b c)*(coord o b x-coord o b y)*
        (coord o c x-coord o c y)+scaled o b*(coord o c x-coord o c y)^2 =
    gram o b c * scaled x y := by
  simp only [gram,coord,scaled,sqDist_coords]
  ring

theorem line_identity (o b x y : Plane)
    (hx : gram o b x=0) (hy : gram o b y=0) :
    (coord o b x-coord o b y)^2=4*scaled o b*scaled x y := by
  have wx : wedge o b x=0 := by rw [gram_wedge] at hx; nlinarith [sq_nonneg (wedge o b x)]
  have wy : wedge o b y=0 := by rw [gram_wedge] at hy; nlinarith [sq_nonneg (wedge o b y)]
  have ident : (coord o b x-coord o b y)^2+16*(wedge o b x-wedge o b y)^2 =
      4*scaled o b*scaled x y := by
    simp only [coord,scaled,sqDist_coords,wedge]
    ring
  simpa [wx,wy] using ident

#print axioms ev_inj
#print axioms full_identity
#print axioms line_identity
end Erdos132.QuadraticPalette
