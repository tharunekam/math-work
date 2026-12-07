import RhombusPolarization

namespace Erdos132.RhombusDiameter
open Erdos132.RhombusPolarization (Plane polarization same_midpoint)

/-- A simultaneous farthest point from the shorter diagonal of a parallelogram
cannot dominate both of its distances to the longer diagonal. -/
theorem diagonal_le {A B C D X : Plane} (mid : A+B=C+D)
    (ax : (dist A X)^2 ≤ (dist C X)^2)
    (bx : (dist B X)^2 ≤ (dist D X)^2) :
    (dist A B)^2 ≤ (dist C D)^2 := by
  have a := polarization mid X A
  have b := polarization mid X B
  have c := polarization mid X C
  have d := polarization mid X D
  simp only [dist_self, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, sub_zero,
    dist_comm B A, dist_comm C A, dist_comm D A, dist_comm C B,
    dist_comm D B, dist_comm D C] at a b c d
  linarith only [a,b,c,d,ax,bx]

theorem no_double_diameter {A B C D X : Plane} {r : ℝ} (hab : A ≠ B) (hcd : C ≠ D)
    (ca : dist C A=r) (cb : dist C B=r) (da : dist D A=r) (db : dist D B=r)
    (long : (dist C D)^2 < (dist A B)^2)
    (ax : (dist A X)^2 ≤ (dist C X)^2)
    (bx : (dist B X)^2 ≤ (dist D X)^2) : False :=
  (not_lt_of_ge (diagonal_le (same_midpoint hab hcd ca cb da db) ax bx)) long

/-- This is the sole collinear old-anchor case across all finite four-colour
spectra. Sites 0 and 1 have squared distance nine times the short unit.
Sites 2 and 3 and the four cross edges have squared distance three times it. -/
theorem core5434 (f : Fin 6 ↪ Plane) (X : Plane) {s : ℝ} (pos : 0 < s)
    (h01 : (dist (f 0) (f 1))^2=9*s) (h23 : (dist (f 2) (f 3))^2=3*s)
    (h02 : (dist (f 0) (f 2))^2=3*s) (h03 : (dist (f 0) (f 3))^2=3*s)
    (h12 : (dist (f 1) (f 2))^2=3*s) (h13 : (dist (f 1) (f 3))^2=3*s)
    (ax : (dist (f 0) X)^2 ≤ (dist (f 2) X)^2)
    (bx : (dist (f 1) X)^2 ≤ (dist (f 3) X)^2) : False := by
  have side {a b : Fin 6} (e : (dist (f a) (f b))^2=3*s) :
      dist (f b) (f a)=Real.sqrt (3*s) := by
    rw [dist_comm,←e,Real.sqrt_sq dist_nonneg]
  apply no_double_diameter (f.injective.ne (by decide : (0 : Fin 6) ≠ 1))
    (f.injective.ne (by decide : (2 : Fin 6) ≠ 3))
    (side h02) (side h12) (side h03) (side h13) _ ax bx
  linarith only [pos,h01,h23]

end Erdos132.RhombusDiameter

#print axioms Erdos132.RhombusDiameter.diagonal_le
#print axioms Erdos132.RhombusDiameter.no_double_diameter
#print axioms Erdos132.RhombusDiameter.core5434
