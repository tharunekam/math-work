import PhysicalObserverIntervalSoundness

namespace Erdos132.ObserverInterval
open Erdos132.RoundedInterval
open Erdos132.ObserverCharts (Point dist2)

private theorem mul_ok {D : Int} {a b : Box} (h : (mul D a b).ok=true) :
    a.ok=true ∧ b.ok=true := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1

/-- Circle-difference coordinates enclose the actual observer. Giving all
three supplied radii the value zero also covers three equal unknown radii,
since only their pairwise differences enter the two affine equations. -/
theorem cramer_rep {D : Int} {a b c : PointBox} {x y z w : Point} {u v k : ℝ}
    {ra rb rc : Box} (hd : 0<D) (ha : Represents D a x) (hb : Represents D b y)
    (hc : Represents D c z) (ua : Rep D ra u) (vb : Rep D rb v) (kc : Rep D rc k)
    (ab : dist2 w x-dist2 w y=u-v) (ac : dist2 w x-dist2 w z=u-k)
    (away : outsideZero (det D a b c)=true)
    (ox : (cramer D a b c ra rb rc).1.ok=true) (oy : (cramer D a b c ra rb rc).2.ok=true) :
    Represents D (cramer D a b c ra rb rc) w := by
  have dx:=divided_ok ox
  have dy:=divided_ok oy
  have mx:=Bool.and_eq_true_iff.mp dx.1
  have my:=Bool.and_eq_true_iff.mp dy.1
  have le:=rhs_rep hd ha hb ua vb (mul_ok mx.1).1
  have ri:=rhs_rep hd ha hc ua kc (mul_ok mx.2).2
  have de:=det_rep hd ha hb hc dx.2
  have nz:=nonzero_of_outside de away
  obtain ⟨wx,wy⟩:=ObserverCharts.cramer x y z w nz
  simp only [ObserverCharts.rhs,ab,ac] at wx wy
  constructor
  · rw [wx]
    exact divided_rep hd (sub_rep (mul_rep hd le (times_rep 2 (sub_rep hc.2 ha.2)) mx.1)
      (mul_rep hd (times_rep 2 (sub_rep hb.2 ha.2)) ri mx.2)) de ox
  · rw [wy]
    exact divided_rep hd (sub_rep (mul_rep hd (times_rep 2 (sub_rep hb.1 ha.1)) ri my.1)
      (mul_rep hd (times_rep 2 (sub_rep hc.1 ha.1)) le my.2)) de oy

theorem brackets_rep {D : Int} {a b : Box} {x : ℝ} (ha : Rep D a x) (hb : Rep D b x) :
    Rep D (brackets a b) x := by
  change ((max (lower a) (lower b):Int):ℝ)≤D*x ∧ D*x≤((min (upper a) (upper b):Int):ℝ)
  constructor
  · by_cases ord : lower a≤lower b
    · rw [max_eq_right ord]
      exact hb.1
    · rw [max_eq_left (le_of_not_ge ord)]
      exact ha.1
  · by_cases ord : upper a≤upper b
    · rw [min_eq_left ord]
      exact ha.2
    · rw [min_eq_right (le_of_not_ge ord)]
      exact hb.2

theorem brackets_valid {D : Int} {a b : Box} {x : ℝ} (ha : Rep D a x) (hb : Rep D b x) :
    (brackets a b).ok=true := by
  have h:=brackets_rep ha hb
  have realBounds:=h.1.trans h.2
  change decide (max (lower a) (lower b)≤min (upper a) (upper b))=true
  apply decide_eq_true
  exact_mod_cast realBounds

end Erdos132.ObserverInterval
#print axioms Erdos132.ObserverInterval.cramer_rep
#print axioms Erdos132.ObserverInterval.brackets_valid
