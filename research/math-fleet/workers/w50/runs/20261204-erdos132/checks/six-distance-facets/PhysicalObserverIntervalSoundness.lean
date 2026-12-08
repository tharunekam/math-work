import PhysicalObserverIntervalCore
import PhysicalObserverCharts
import RoundedIntervalSquareRoot

namespace Erdos132.ObserverInterval
open Erdos132.RoundedInterval
open Erdos132.ObserverCharts (Point)

def Represents (D : Int) (p : PointBox) (x : Point) : Prop :=
  Rep D p.1 x.1 ∧ Rep D p.2 x.2

theorem scaledCenter_rep {c : Int} {x : ℝ}
    (hx : (c:ℝ)-3≤10000000000*x ∧ 10000000000*x≤(c:ℝ)+3) :
    Rep stride (scaledCenter c) x := by
  change (↑((c-3)*1000000000000):ℝ)≤(10000000000000000000000:ℝ)*x ∧
    (10000000000000000000000:ℝ)*x≤(↑((c+3)*1000000000000):ℝ)
  push_cast
  constructor <;> linarith only [hx.1,hx.2]

theorem times_rep {D : Int} {a : Box} {x : ℝ} (n : Nat) (h : Rep D a x) :
    Rep D (times n a) (n*x) := by
  change (↑((n:Int)*lower a):ℝ)≤D*(n*x) ∧ D*(n*x)≤(↑((n:Int)*upper a):ℝ)
  push_cast
  have nn : (0:ℝ)≤n:=Nat.cast_nonneg _
  constructor
  · calc
      (n:ℝ)*lower a ≤ n*(D*x) := mul_le_mul_of_nonneg_left h.1 nn
      _ = D*(n*x) := by ring
  · calc
      (D:ℝ)*(n*x)=n*(D*x) := by ring
      _ ≤ n*upper a := mul_le_mul_of_nonneg_left h.2 nn

theorem neg_rep {D : Int} {a : Box} {x : ℝ} (h : Rep D a x) : Rep D (neg a) (-x) := by
  change (↑(-upper a):ℝ)≤D*(-x) ∧ D*(-x)≤(↑(-lower a):ℝ)
  push_cast
  constructor <;> linarith only [h.1,h.2]

theorem divided_ok {D : Int} {a b : Box} (ok : (divided D a b).ok=true) :
    a.ok=true ∧ b.ok=true := by
  by_cases hn : upper b<0
  · simp only [divided,if_pos hn] at ok
    exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  · simp only [divided,if_neg hn] at ok
    exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1

theorem divided_rep {D : Int} {a b : Box} {x y : ℝ} (hd : 0<D) (ha : Rep D a x)
    (hb : Rep D b y) (ok : (divided D a b).ok=true) : Rep D (divided D a b) (x/y) := by
  by_cases hn : upper b<0
  · simp only [divided,if_pos hn] at ok ⊢
    simpa only [neg_div_neg_eq] using divPos_rep hd (neg_rep ha) (neg_rep hb) ok
  · simp only [divided,if_neg hn] at ok ⊢
    exact divPos_rep hd ha hb ok

theorem norm_rep {D : Int} {a : PointBox} {x : Point} (hd : 0<D) (ha : Represents D a x)
    (ok : (norm D a).ok=true) : Rep D (norm D a) (ObserverCharts.norm2 x) := by
  obtain ⟨xo,yo⟩:=Bool.and_eq_true_iff.mp ok
  exact add_rep (sq_rep hd ha.1 xo) (sq_rep hd ha.2 yo)

theorem metric_rep {D : Int} {a b : PointBox} {x y : Point} (hd : 0<D)
    (ha : Represents D a x) (hb : Represents D b y) (ok : (metric D a b).ok=true) :
    Rep D (metric D a b) (ObserverCharts.dist2 x y) :=
  norm_rep hd (x:=(x.1-y.1,x.2-y.2)) ⟨sub_rep ha.1 hb.1,sub_rep ha.2 hb.2⟩ ok

theorem det_rep {D : Int} {a b c : PointBox} {x y z : Point} (hd : 0<D)
    (ha : Represents D a x) (hb : Represents D b y) (hc : Represents D c z)
    (ok : (det D a b c).ok=true) : Rep D (det D a b c) (ObserverCharts.det x y z) := by
  obtain ⟨lo,hi⟩:=Bool.and_eq_true_iff.mp ok
  exact sub_rep
    (mul_rep hd (times_rep 2 (sub_rep hb.1 ha.1)) (times_rep 2 (sub_rep hc.2 ha.2)) lo)
    (mul_rep hd (times_rep 2 (sub_rep hb.2 ha.2)) (times_rep 2 (sub_rep hc.1 ha.1)) hi)

theorem rhs_rep {D : Int} {a b : PointBox} {x y : Point} {ra rb : Box} {u v : ℝ}
    (hd : 0<D) (ha : Represents D a x) (hb : Represents D b y) (ua : Rep D ra u)
    (vb : Rep D rb v) (ok : (rhs D a b ra rb).ok=true) :
    Rep D (rhs D a b ra rb) (ObserverCharts.rhs x y u v) := by
  have normok:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  exact add_rep (sub_rep (norm_rep hd hb normok.1) (norm_rep hd ha normok.2)) (sub_rep ua vb)

theorem nonzero_of_outside {D : Int} {a : Box} {x : ℝ} (ha : Rep D a x)
    (ok : outsideZero a=true) : x≠0 := by
  rintro rfl
  have excluded : upper a<0 ∨ 0<lower a := of_decide_eq_true ok
  rcases excluded with neg|pos
  · have hr : (upper a:ℝ)<0 := by exact_mod_cast neg
    have z : (0:ℝ)≤upper a := by simpa using ha.2
    exact (not_lt_of_ge z) hr
  · have hr : (0:ℝ)<lower a := by exact_mod_cast pos
    have z : (lower a:ℝ)≤0 := by simpa using ha.1
    exact (not_lt_of_ge z) hr

theorem commonCircle_false {D : Int} {a b c : PointBox} {x y z w : Point} {R : ℝ} {rad : Box}
    (hd : 0<D) (ha : Represents D a x) (hb : Represents D b y) (hc : Represents D c z)
    (hr : Rep D rad R) (atX : ObserverCharts.dist2 w x=R) (atY : ObserverCharts.dist2 w y=R)
    (atZ : ObserverCharts.dist2 w z=R) (ok : excludesCommonCircle D a b c rad=true) : False := by
  obtain ⟨both,cut⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨sidesOK,areaOK⟩:=Bool.and_eq_true_iff.mp both
  have lastInputs:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sidesOK).1
  have firstInputs:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp lastInputs.1).1
  have areaInputs:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp areaOK).1
  have de:=det_rep hd ha hb hc (Bool.and_eq_true_iff.mp areaInputs.1).1
  have sided:=mul_rep hd (mul_rep hd (metric_rep hd ha hb firstInputs.1)
    (metric_rep hd ha hc firstInputs.2) lastInputs.1) (metric_rep hd hb hc lastInputs.2) sidesOK
  have area:=mul_rep hd (sq_rep hd de areaInputs.1) hr areaOK
  let S:=mul D (mul D (metric D a b) (metric D a c)) (metric D b c)
  let T:=mul D (sq D (det D a b c)) rad
  have hI : upper T<4*lower S := of_decide_eq_true cut
  have hR : (upper T:ℝ)<4*lower S := by exact_mod_cast hI
  apply ObserverCharts.unresolved_chart_impossible x y z w R atX atY atZ
  have dp : (0:ℝ)<D := by exact_mod_cast hd
  apply (mul_lt_mul_left dp).mp
  have l : (lower S:ℝ)≤D*(ObserverCharts.dist2 x y*ObserverCharts.dist2 x z*ObserverCharts.dist2 y z) := sided.1
  have u : (D:ℝ)*((ObserverCharts.det x y z)^2*R)≤upper T := area.2
  linarith only [hR,l,u]

end Erdos132.ObserverInterval
#print axioms Erdos132.ObserverInterval.det_rep
#print axioms Erdos132.ObserverInterval.commonCircle_false
