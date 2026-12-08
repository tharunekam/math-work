import PhysicalObserverDiameterCore
import PhysicalObserverCramerSoundness

namespace Erdos132.ObserverDiameter
open Erdos132.RoundedInterval
open Erdos132.ObserverPatterns (Model site determinant)
open Erdos132.ObserverInterval (stride metric outsideZero Represents)
open Erdos132.ObserverCharts (Point dist2)

/-- Each model supplies an explicit obstruction to a point having all seven
spokes equal to the diameter, without any assumed a priori upper bound on
that diameter. -/
theorem excludes_diameter_center (M : Model) (cert : Witness) (ok : checked M cert=true)
    (p : Nat → Point) (w : Point) (R : ℝ)
    (coordinate : ∀ i, i<7 → Represents stride (site M i) (p i))
    (maximum : ∀ i j, i<7 → j<7 → dist2 (p i) (p j)≤R)
    (all : ∀ i, i<7 → dist2 w (p i)=R) : False := by
  let t:=cert.triple
  let e:=determinant M t
  let c:=center M cert
  let l:=lowSpoke M cert
  let h:=comparator M cert
  have record : t.1<7 ∧ t.2.1<7 ∧ t.2.2<7 ∧ cert.shorter<7 ∧ cert.target.1<7 ∧ cert.target.2<7 ∧
      e.ok=true ∧ outsideZero e=true ∧ c.1.ok=true ∧ c.2.ok=true ∧ l.ok=true ∧ h.ok=true ∧ upper l<lower h :=
    of_decide_eq_true ok
  obtain ⟨ia,ib,ic,is,ij,ik,_,away,xc,yc,lc,hc,separated⟩:=record
  have centerH : Represents stride c w :=
    ObserverInterval.cramer_rep (by decide : 0<stride) (coordinate _ ia) (coordinate _ ib) (coordinate _ ic)
      (zero_rep stride) (zero_rep stride) (zero_rep stride)
      (by simp only [all _ ia,all _ ib,sub_self]) (by simp only [all _ ia,all _ ic,sub_self]) away xc yc
  have first : Rep stride l (dist2 w (p cert.shorter)) :=
    ObserverInterval.metric_rep (by decide : 0<stride) centerH (coordinate _ is) lc
  rw [all _ is] at first
  have sep : (upper l:ℝ)<lower h := by exact_mod_cast separated
  have hi : (lower h:ℝ)≤stride*R := by
    cases ht : cert.old with
    | true =>
      have grade : (metric stride (site M cert.target.1) (site M cert.target.2)).ok=true := by
        simpa only [h,comparator,ht,if_true] using hc
      have lower:= (ObserverInterval.metric_rep (by decide : 0<stride)
        (coordinate _ ij) (coordinate _ ik) grade).1
      have positive : (0:ℝ)≤stride := by norm_num [stride]
      simpa only [h,comparator,ht,if_true] using
        lower.trans (mul_le_mul_of_nonneg_left (maximum _ _ ij ik) positive)
    | false =>
      have grade : (metric stride c (site M cert.target.1)).ok=true := by
        simpa only [h,c,comparator,ht,Bool.false_eq_true,if_false] using hc
      have lower:=(ObserverInterval.metric_rep (by decide : 0<stride) centerH (coordinate _ ij) grade).1
      rw [all _ ij] at lower
      simpa only [h,c,comparator,ht,Bool.false_eq_true,if_false] using lower
  exact (not_lt_of_ge (hi.trans first.2)) sep

private theorem scalar_three (x y z : ℝ) : (x+y+z)^2≤3*(x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem three_hops (x a b y : Point) :
    dist2 x y≤3*(dist2 x a+dist2 a b+dist2 b y) := by
  have h:=add_le_add (scalar_three (x.1-a.1) (a.1-b.1) (b.1-y.1))
      (scalar_three (x.2-a.2) (a.2-b.2) (b.2-y.2))
  unfold dist2
  nlinarith only [h]

theorem nine_old (x a b y : Point) (U : ℝ)
    (xa : dist2 x a≤U) (ab : dist2 a b≤U) (byy : dist2 b y≤U) : dist2 x y≤9*U := by
  linarith only [three_hops x a b y,xa,ab,byy]

/-- Every observer attached to this core has an old spoke; two such spokes
and one old anchor edge give the global diameter-squared upper bound 9U. -/
theorem observer_has_old (M : Model) (cert : Witness) (ok : checked M cert=true)
    (p : Nat → Point) (w : Point) (R U : ℝ) (coordinate : ∀ i, i<7 → Represents stride (site M i) (p i))
    (maximum : ∀ i j,i<7 → j<7 → dist2 (p i) (p j)≤R)
    (palette : ∀ i,i<7 → dist2 w (p i)≤U ∨ dist2 w (p i)=R) : ∃ i,i<7 ∧ dist2 w (p i)≤U := by
  by_contra! bad
  apply excludes_diameter_center M cert ok p w R coordinate maximum
  intro i hi
  exact (palette i hi).resolve_left (not_le_of_gt (bad i hi))

end Erdos132.ObserverDiameter
#print axioms Erdos132.ObserverDiameter.excludes_diameter_center
#print axioms Erdos132.ObserverDiameter.nine_old
#print axioms Erdos132.ObserverDiameter.observer_has_old
