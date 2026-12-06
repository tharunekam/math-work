import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77RationalFrames

variable {X I : Type*} [Fintype X]

/-- Rational Euclidean scalar product on the finite coordinate set. -/
def dot (x y : X → ℚ) : ℚ := ∑i,x i*y i

theorem dot_comm (x y : X → ℚ) : dot x y=dot y x :=
  Finset.sum_congr rfl (fun i _=>mul_comm _ _)

private theorem dot_sub_right (x u v : X → ℚ) :
    dot x (fun i=>u i-v i)=dot x u-dot x v := by
  simp only [dot,mul_sub,Finset.sum_sub_distrib]

private theorem dot_sub_left (x u v : X → ℚ) :
    dot (fun i=>u i-v i) x=dot u x-dot v x := by
  simp only [dot,sub_mul,Finset.sum_sub_distrib]

private theorem dot_affine_left (x a y : X → ℚ) (c : ℚ) :
    dot (fun i=>x i-c*a i) y=dot x y-c*dot a y := by
  simp only [dot,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

private theorem dot_affine_right (x y a : X → ℚ) (c : ℚ) :
    dot x (fun i=>y i-c*a i)=dot x y-c*dot x a := by
  rw [dot_comm x,dot_affine_left,dot_comm y x,dot_comm a x]

/-- A rational Householder reflection, defined as the identity at zero. -/
def reflect (a x : X → ℚ) (i : X) : ℚ :=
  x i-(2*dot x a/dot a a)*a i

theorem reflect_preserves (a x y : X → ℚ) :
    dot (reflect a x) (reflect a y)=dot x y := by
  unfold reflect
  rw [dot_affine_left,dot_affine_right,dot_affine_right,dot_comm a y]
  by_cases sq : dot a a=0
  · simp [sq]
  · field_simp [sq]
    <;> ring

theorem reflect_fix (a x : X → ℚ) (perp : dot x a=0) : reflect a x=x := by
  funext i
  simp [reflect,perp]

private theorem eq_of_norm_zero (x : X → ℚ) (h : dot x x=0) : ∀i,x i=0 := by
  intro i
  have bound:=Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>x j*x j)
    (fun j _=>mul_self_nonneg (x j)) (Finset.mem_univ i)
  change x i*x i≤dot x x at bound
  rw [h] at bound
  exact mul_self_eq_zero.mp (le_antisymm bound (mul_self_nonneg _))

theorem reflect_equal_norm (u v : X → ℚ) (norm : dot u u=dot v v) :
    reflect (fun i=>u i-v i) u=v := by
  let a:=fun i=>u i-v i
  have diff : 2*dot u a=dot a a := by
    change 2*dot u (fun i=>u i-v i)=dot (fun i=>u i-v i) (fun i=>u i-v i)
    rw [dot_sub_left,dot_sub_right,dot_sub_right,dot_comm v u,norm]
    ring
  by_cases zero : dot a a=0
  · have same (i : X) : u i=v i:=sub_eq_zero.mp (eq_of_norm_zero a zero i)
    funext i
    change u i-(2*dot u a/dot a a)*a i=v i
    simpa only [zero,div_zero,zero_mul,sub_zero] using same i
  · funext i
    change u i-(2*dot u a/dot a a)*a i=v i
    rw [diff,div_self zero,one_mul]
    dsimp only [a]
    ring

/-- Elementary rational alignment of two finite families having identical
Gram matrices. Each new reflection fixes every vector aligned earlier. -/
theorem align_on (F H : I → X → ℚ)
    (gram : ∀i j,dot (F i) (F j)=dot (H i) (H j)) (S : Finset I) :
    ∃U : (X → ℚ) → X → ℚ,(∀x y,dot (U x) (U y)=dot x y) ∧ ∀i∈S,U (F i)=H i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨id,fun _ _=>rfl,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨U,isom,aligned⟩:=ih
    let a:=fun z=>U (F i) z-H i z
    have align_i : reflect a (U (F i))=H i :=
      reflect_equal_norm _ _ ((isom _ _).trans (gram i i))
    refine ⟨fun x=>reflect a (U x),fun x y=>(reflect_preserves _ _ _).trans (isom x y),?_⟩
    intro j hj
    obtain eqn|old:=Finset.mem_insert.mp hj
    · subst j
      exact align_i
    · have perp : dot (U (F j)) a=0 := by
        change dot (U (F j)) (fun z=>U (F i) z-H i z)=0
        rw [dot_sub_right,isom,aligned j old,gram j i,sub_self]
      exact (reflect_fix _ _ perp).trans (aligned j old)

end Erdos77RationalFrames

#print axioms Erdos77RationalFrames.dot_comm
#print axioms Erdos77RationalFrames.reflect_preserves
#print axioms Erdos77RationalFrames.reflect_fix
#print axioms Erdos77RationalFrames.reflect_equal_norm
#print axioms Erdos77RationalFrames.align_on
