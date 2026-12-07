import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

noncomputable section

namespace Erdos132.CircleOrbitGram

abbrev XY := ℝ×ℝ
def dot (p q : XY) : ℝ := p.1*q.1+p.2*q.2
def det (p q : XY) : ℝ := p.1*q.2-p.2*q.1
def sq (p : XY) : ℝ := dot p p
def d2 (p q : XY) : ℝ := sq (p-q)

/-- The three cubic constraints use only the three observer Gram entries. -/
theorem cubic (p q z : XY) :
    let P := sq p
    let Q := sq q
    let T := dot p q
    let U := sq z+P-d2 p z
    let V := sq z+Q-d2 q z
    Q*U^2-2*T*U*V+P*V^2=4*sq z*(P*Q-T^2) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases z with ⟨g,h⟩
  dsimp [dot,sq,d2]
  ring

theorem gram_area (p q : XY) : sq p*sq q-(dot p q)^2=(det p q)^2 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  dsimp [sq,dot,det]
  ring

/-- With a fixed independent observer frame, two dot measurements
determine the point. The denominator is the Gram determinant. -/
theorem reconstruction (p q z : XY) :
    let P := sq p
    let Q := sq q
    let T := dot p q
    let u := dot p z
    let v := dot q z
    let G := P*Q-T^2
    ((Q*u-T*v)*p.1+(P*v-T*u)*q.1=G*z.1) ∧
      ((Q*u-T*v)*p.2+(P*v-T*u)*q.2=G*z.2) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases z with ⟨g,h⟩
  dsimp [sq,dot]
  constructor <;> ring

private theorem difference (p z w : XY) : d2 p z-d2 p w=sq z-sq w-2*dot p (z-w) := by
  rcases p with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  rcases w with ⟨g,h⟩
  dsimp [d2,sq,dot]
  ring

private theorem bilinear_det (p q v w : XY) :
    (-2*dot p v)*(-2*dot q w)-(-2*dot p w)*(-2*dot q v)=4*det p q*det v w := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases v with ⟨g,h⟩
  rcases w with ⟨i,j⟩
  dsimp [dot,det]
  ring

/-- The orientation of a measured grid triple fixes the sign of the
observer determinant whenever the original cyclic triple is positive. -/
theorem grid_orientation (p q a b c : XY) (hb : sq b=sq a) (hc : sq c=sq a) :
    (d2 p b-d2 p a)*(d2 q c-d2 q a)-(d2 p c-d2 p a)*(d2 q b-d2 q a)
      =4*det p q*det (b-a) (c-a) := by
  rw [difference p b a,difference q c a,difference p c a,difference q b a,hb,hc]
  convert bilinear_det p q (b-a) (c-a) using 1 <;> ring

/-- When det(p,q)=0 the two squared measurements lie on a line; its
slope and intercept recover the observer norms for p,q distinct and nonzero. -/
theorem collinear_line (p q z : XY) (h : det p q=0) :
    sq p*d2 q z-dot p q*d2 p z=(sq p-dot p q)*sq z+dot p q*(dot p q-sq p) := by
  have all : sq p*d2 q z-dot p q*d2 p z =
      (sq p-dot p q)*sq z+dot p q*(dot p q-sq p)+det p q*(det p q-2*det p z) := by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    rcases z with ⟨g,k⟩
    dsimp [sq,d2,dot,det]
    ring
  simpa only [h,zero_mul,add_zero] using all

end Erdos132.CircleOrbitGram
end
#print axioms Erdos132.CircleOrbitGram.cubic
#print axioms Erdos132.CircleOrbitGram.gram_area
#print axioms Erdos132.CircleOrbitGram.grid_orientation
#print axioms Erdos132.CircleOrbitGram.collinear_line
#print axioms Erdos132.CircleOrbitGram.reconstruction
