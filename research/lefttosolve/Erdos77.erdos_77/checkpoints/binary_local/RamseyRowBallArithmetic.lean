import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77RowBalls

/-- Turán's native edge bound, in the form that counts diagonal entries together
with the two orientations of each missing edge. -/
theorem turan_deficit {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : ℕ} (positive : 0<a) (free : G.CliqueFree (a+1)) :
    (Fintype.card V)^2+2*a*G.edgeFinset.card≤a*(Fintype.card V)^2:=by
  let n:=Fintype.card V
  have one : G.edgeFinset.card≤(SimpleGraph.turanGraph n a).edgeFinset.card:=by
    rw [SimpleGraph.card_edgeFinset_turanGraph]
    exact free.card_edgeFinset_le
  have cap:=(Nat.mul_le_mul_left (2*a) one).trans SimpleGraph.mul_card_edgeFinset_turanGraph_le
  calc
    n^2+2*a*G.edgeFinset.card≤n^2+(a-1)*n^2:=Nat.add_le_add_left cap _
    _=(a-1+1)*n^2:=by ring
    _=a*n^2:=by rw [Nat.sub_add_cancel positive]

/-- The red and blue close-neighbor classes have orders u and v. Their unordered
same-side missing-edge counts are h and j. Every cross pair charges one endpoint,
while every same-side disruption charges both. -/
theorem two_class_radius {u v a b h j D : ℕ} (scale : 2≤max a b)
    (red : u*u≤a*(2*h+u)) (blue : v*v≤b*(2*j+v))
    (budget : 2*h+2*j+u*v≤D*(u+v)) :
    u+v≤max a b*(D+1):=by
  let m:=max a b
  have A : u*u≤m*(2*h+u):=red.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
  have B : v*v≤m*(2*j+v):=blue.trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  have C : 2*(u*v)≤m*(u*v):=Nat.mul_le_mul_right _ scale
  have P : (u+v)*(u+v)≤(m*(D+1))*(u+v):=calc
    _ = u*u+v*v+2*(u*v):=by ring
    _ ≤ m*(2*h+u)+m*(2*j+v)+m*(u*v):=Nat.add_le_add (Nat.add_le_add A B) C
    _ = m*((2*h+2*j+u*v)+(u+v)):=by ring
    _ ≤ m*(D*(u+v)+(u+v)):=Nat.mul_le_mul_left _ (Nat.add_le_add_right budget _)
    _ = (m*(D+1))*(u+v):=by ring
  by_cases zero:u+v=0
  · omega
  · by_contra! bad
    exact (Nat.not_lt_of_ge P) (Nat.mul_lt_mul_of_pos_right bad (Nat.pos_of_ne_zero zero))

/-- The exceptional cap-one/cap-one case carries an exact factor four thirds.
A five-cycle at radius two attains it. -/
theorem triangle_radius {u v h j D : ℕ}
    (red : u*u≤2*h+u) (blue : v*v≤2*j+v) (budget : 2*h+2*j+u*v≤D*(u+v)) :
    3*(u+v)≤4*(D+1):=by
  have amgm : 2*(u*v)≤u*u+v*v:=by
    have z : (2:ℤ)*((u:ℤ)*v)≤(u:ℤ)*u+(v:ℤ)*v:=by nlinarith only [sq_nonneg ((u:ℤ)-v)]
    exact_mod_cast z
  have sum : u*u+v*v+u*v≤(D+1)*(u+v):=by nlinarith only [red,blue,budget]
  have p : (3*(u+v))*(u+v)≤(4*(D+1))*(u+v):=by nlinarith only [sum,amgm]
  by_cases zero:u+v=0
  · omega
  · by_contra! bad
    exact (Nat.not_lt_of_ge p) (Nat.mul_lt_mul_of_pos_right bad (Nat.pos_of_ne_zero zero))

end Erdos77RowBalls

#print axioms Erdos77RowBalls.turan_deficit
#print axioms Erdos77RowBalls.two_class_radius
#print axioms Erdos77RowBalls.triangle_radius
