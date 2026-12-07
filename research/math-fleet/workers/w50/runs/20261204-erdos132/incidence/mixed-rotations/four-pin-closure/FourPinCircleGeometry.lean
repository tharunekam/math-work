import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.FourPinClosure

/-- Coordinates in this module are scaled by three, making the small circle radius one. -/
def smallCenter (h : ℝ) : Prop := h = 1 ∨ h = 2

def onCircle (h x y : ℝ) : Prop := (x-h)^2+y^2=1

def determinant (p q : ℝ) : ℝ :=
  q^2*(p^2+2)^2-p*q*(p^2+2)*(q^2+2)+p^2*(q^2+2)^2-9*p^2*q^2

private theorem projected_equilateral {u v w t : ℝ}
    (hu : u^2+v^2=3) (hw : w^2+t^2=3) (hd : (u-w)^2+(v-t)^2=3) :
    4*(u^2-u*w+w^2)=9 := by
  have d : (3:ℝ)/2-u*w=v*t := by nlinarith [hu,hw,hd]
  have hv : v^2=3-u^2 := by linarith
  have ht : t^2=3-w^2 := by linarith
  have prod : ((3:ℝ)/2-u*w)^2=(3-u^2)*(3-w^2) := calc
    ((3:ℝ)/2-u*w)^2 = (v*t)^2 := by rw [d]
    _ = v^2*t^2 := by ring
    _ = (3-u^2)*(3-w^2) := by rw [hv,ht]
  nlinarith [prod]

private theorem necessary {p q u w : ℝ}
    (hp : p^2+2 = -2*p*u) (hq : q^2+2 = -2*q*w)
    (axis : 4*(u^2-u*w+w^2)=9) : determinant p q=0 := by
  unfold determinant
  rw [hp,hq]
  calc
    _ = p^2*q^2*(4*(u^2-u*w+w^2)-9) := by ring
    _ = 0 := by rw [axis]; ring

private theorem det_comm (p q : ℝ) : determinant p q=determinant q p := by
  unfold determinant
  ring

private theorem mixed_pos {x : ℝ} (lo : 0<x) (hi : x<3) :
    0 < determinant (x-1) (x-2) := by
  let t := x*(3-x)
  have pt : 0<t := mul_pos lo (sub_pos.mpr hi)
  have top : t≤(9:ℝ)/4 := by
    dsimp [t]
    nlinarith [sq_nonneg (x-(3:ℝ)/2)]
  have quad : 0<2+2*t-t^2 := by
    nlinarith [mul_nonneg pt.le (sub_nonneg.mpr top)]
  have id : determinant (x-1) (x-2)=t*(2+2*t-t^2) := by
    dsimp [determinant,t]
    ring
  rw [id]
  exact mul_pos pt quad

private theorem same_circle {p u : ℝ} (hp : p^2+2 = -2*p*u)
    (lo : -2<p) (hi : p<2) (z : determinant p p=0) : p^2=1 := by
  have id : determinant p p=p^2*(p-1)*(p+1)*(p-2)*(p+2) := by
    unfold determinant
    ring
  rw [id] at z
  have zz : p^2=0 ∨ p-1=0 ∨ p+1=0 ∨ p-2=0 ∨ p+2=0 := by
    simpa only [mul_eq_zero, or_assoc] using z
  rcases zz with e|e|e|e|e
  · have : p=0 := by
      rcases mul_eq_zero.mp (show p*p=0 by simpa only [pow_two] using e) with h|h <;> exact h
    subst p
    norm_num at hp
  · have : p=1 := by linarith
    norm_num [this]
  · have : p= -1 := by linarith
    norm_num [this]
  · linarith
  · linarith

/-- If an equilateral triangle of squared side 3 has one real vertex in (0,3)
and each other vertex lies on one of the two radius-one circle boundaries,
all three vertices are on the same boundary. -/
theorem real_vertex {x u v w t h k : ℝ}
    (lo : 0<x) (hi : x<3) (hc : smallCenter h) (kc : smallCenter k)
    (hu : u^2+v^2=3) (hw : w^2+t^2=3) (hd : (u-w)^2+(v-t)^2=3)
    (cy : onCircle h (x+u) v) (cz : onCircle k (x+w) t) :
    h=k ∧ onCircle h x 0 := by
  unfold onCircle at cy cz ⊢
  have hp : (x-h)^2+2= -2*(x-h)*u := by nlinarith [hu,cy]
  have hq : (x-k)^2+2= -2*(x-k)*w := by nlinarith [hw,cz]
  have z := necessary hp hq (projected_equilateral hu hw hd)
  have eq : h=k := by
    rcases hc with rfl|rfl <;> rcases kc with rfl|rfl
    · rfl
    · exact ((mixed_pos lo hi).ne' z).elim
    · rw [det_comm] at z
      exact ((mixed_pos lo hi).ne' z).elim
    · rfl
  subst k
  have pl : -2<x-h := by rcases hc with rfl|rfl <;> linarith
  have pu : x-h<2 := by rcases hc with rfl|rfl <;> linarith
  exact ⟨rfl,by simpa using same_circle hp pl pu z⟩

/-- A second real vertex forces altitude 3/2 in the scaled chart, beyond either disk. -/
theorem two_real_vertices {u w t : ℝ} (hu : u^2=3)
    (hw : w^2+t^2=3) (hd : (u-w)^2+t^2=3) : 1<t^2 := by
  have h := projected_equilateral (u:=u) (w:=w) (v:=0) (t:=t) (by simpa using hu) hw (by simpa using hd)
  have dot : 2*u*w=3 := by nlinarith [hu,hw,hd]
  nlinarith [h,hu,hw,dot]

abbrev Point := ℝ × ℝ

def sqd (a b : Point) : ℝ := (b.1-a.1)^2+(b.2-a.2)^2

def boundary (a : Point) : Prop := ∃ h, smallCenter h ∧ onCircle h a.1 a.2

def eligible (a : Point) : Prop := boundary a ∨ (a.2=0 ∧ 0<a.1 ∧ a.1<3)

private theorem sqd_comm (a b : Point) : sqd a b=sqd b a := by unfold sqd; ring

private theorem height_le {a : Point} (ha : eligible a) : a.2^2≤1 := by
  rcases ha with ⟨h,_,circle⟩|⟨axis,_,_⟩
  · unfold onCircle at circle
    nlinarith [sq_nonneg (a.1-h)]
  · norm_num [axis]

private theorem no_second_axis {a b c : Point} (ay : a.2=0) (by_ : b.2=0)
    (height : c.2^2≤1) (ab : sqd a b=3) (ac : sqd a c=3) (bc : sqd b c=3) : False := by
  unfold sqd at ab ac bc
  rw [ay,by_] at ab
  rw [ay] at ac
  rw [by_] at bc
  have hyp := two_real_vertices (u:=b.1-a.1) (w:=c.1-a.1) (t:=c.2)
    (by nlinarith [ab]) (by nlinarith [ac]) (by nlinarith [bc])
  exact (not_lt_of_ge height) hyp

private theorem first_boundary {a b c : Point}
    (ea : eligible a) (eb : eligible b) (ec : eligible c)
    (ab : sqd a b=3) (ac : sqd a c=3) (bc : sqd b c=3) : boundary a := by
  rcases ea with existing|⟨ay,lo,hi⟩
  · exact existing
  have bb : boundary b := by
    rcases eb with good|⟨by_,_,_⟩
    · exact good
    · exact (no_second_axis ay by_ (height_le ec) ab ac bc).elim
  have cb : boundary c := by
    rcases ec with good|⟨cy,_,_⟩
    · exact good
    · exact (no_second_axis ay cy (height_le eb) ac ab ((sqd_comm c b).trans bc)).elim
  obtain ⟨h,hc,hy⟩ := bb
  obtain ⟨k,kc,hz⟩ := cb
  unfold sqd at ab ac bc
  rw [ay] at ab ac
  have dir := real_vertex (x:=a.1) (u:=b.1-a.1) (v:=b.2)
    (w:=c.1-a.1) (t:=c.2) lo hi hc kc
    (by nlinarith [ab]) (by nlinarith [ac]) (by nlinarith [bc])
    (by simpa only [show a.1+(b.1-a.1)=b.1 by ring] using hy)
    (by simpa only [show a.1+(c.1-a.1)=c.1 by ring] using hz)
  exact ⟨h,hc,by simpa only [ay] using dir.2⟩

/-- A prospective additional equilateral block entirely consists of boundary points. -/
theorem all_boundary {a b c : Point}
    (ea : eligible a) (eb : eligible b) (ec : eligible c)
    (ab : sqd a b=3) (ac : sqd a c=3) (bc : sqd b c=3) :
    boundary a ∧ boundary b ∧ boundary c := by
  exact ⟨first_boundary ea eb ec ab ac bc,
    first_boundary eb ea ec ((sqd_comm b a).trans ab) bc ac,
    first_boundary ec ea eb ((sqd_comm c a).trans ac) ((sqd_comm c b).trans bc) ab⟩

end Erdos132.FourPinClosure

#print axioms Erdos132.FourPinClosure.real_vertex
#print axioms Erdos132.FourPinClosure.two_real_vertices

#print axioms Erdos132.FourPinClosure.all_boundary
