import ThreeSpokeAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.BinarySpokes
open Finset Erdos132.PlanarGram Erdos132.ThreeSpokeAlgebra
abbrev Bits := Bool × Bool × Bool
abbrev Offset := Bool × Bool
def digit (p : Bool) : ℝ := if p then 1 else 0
def inverse (p : Bits) : Bits := (!p.1,!p.2.1,!p.2.2)
def code (p : Bits) : Offset := (xor p.1 p.2.1,xor p.1 p.2.2)
private theorem same_or_inverse : ∀p q : Bits, code p=code q→p=q ∨ q=inverse p := by decide

def first (p : Bits) := digit p.1
def leftDiff (p : Bits) := first p-digit p.2.1
def rightDiff (p : Bits) := first p-digit p.2.2

structure Spoke (a b c x : Plane) (l B : ℝ) (p : Bits) : Prop where
  a_sq : sqDist x a=l+B*first p
  b_sq : sqDist x b=l+B*digit p.2.1
  c_sq : sqDist x c=l+B*digit p.2.2

private theorem unequal (r s g : ℝ) (det : delta r s g≠0) (angle : g≠0)
    (atB : 2*r-g≠0) (atC : 2*s-g≠0) (p : Bits) :
    linear r s g (first p) (leftDiff p) (rightDiff p) ≠
      linear r s g (first (inverse p)) (leftDiff (inverse p)) (rightDiff (inverse p)) := by
  intro eq
  rcases p with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp only [linear,first,leftDiff,rightDiff,digit,inverse,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true] at eq <;>
    first
    | apply det; unfold delta at eq ⊢; first | linear_combination eq | linear_combination -eq
    | apply mul_ne_zero angle atB; unfold delta at eq; first | linear_combination eq | linear_combination -eq
    | apply mul_ne_zero angle atC; unfold delta at eq; first | linear_combination eq | linear_combination -eq
    | apply mul_ne_zero atB atC; unfold delta at eq; first | linear_combination eq | linear_combination -eq

private theorem quad_inverse (r s g : ℝ) (p : Bits) :
    quadratic r s g (leftDiff p) (rightDiff p)=quadratic r s g (leftDiff (inverse p)) (rightDiff (inverse p)) := by
  rcases p with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp [quadratic,leftDiff,rightDiff,first,digit,inverse] <;> ring

/-- At most four observers see a noncollinear, nonright triangle in a
common two-element palette. Both possible distances may include zero. -/
theorem card_le_four (T : Finset Plane) (a b c : Plane) (l B : ℝ) (nz : B≠0)
    (det : delta (sqDist a b) (sqDist a c) (dot2 a b c)≠0)
    (angle : dot2 a b c≠0) (atB : 2*sqDist a b-dot2 a b c≠0)
    (atC : 2*sqDist a c-dot2 a b c≠0)
    (sp : ∀x∈T,∃p : Bits,Spoke a b c x l B p) : T.card≤4 := by
  classical
  let r := sqDist a b
  let s := sqDist a c
  let g := dot2 a b c
  have unique {p : Bits} {x y : Plane} (X : Spoke a b c x l B p) (Y : Spoke a b c y l B p) : x=y := by
    have z := outsider_pair a b c x y X.a_sq X.b_sq X.c_sq Y.a_sq Y.b_sq Y.c_sq
    dsimp only at z
    have d : delta r s g*sqDist x y=0 := by simpa [r,s,g,quadratic] using z
    have q := (mul_eq_zero.mp d).resolve_left det
    by_contra ne
    exact (sqDist_pos ne).ne' q
  have disjoint {p : Bits} {x y : Plane} (X : Spoke a b c x l B p) (Y : Spoke a b c y l B (inverse p)) : False := by
    have v := common_level a b c x X.a_sq X.b_sq X.c_sq
    have w := common_level a b c y Y.a_sq Y.b_sq Y.c_sq
    change delta r s g*l=constantTerm r s g+B*linear r s g (first p) (leftDiff p) (rightDiff p)+
      B^2*quadratic r s g (leftDiff p) (rightDiff p) at v
    change delta r s g*l=constantTerm r s g+B*linear r s g (first (inverse p)) (leftDiff (inverse p)) (rightDiff (inverse p))+
      B^2*quadratic r s g (leftDiff (inverse p)) (rightDiff (inverse p)) at w
    rw [←quad_inverse r s g p] at w
    apply unequal r s g det angle atB atC p
    apply mul_left_cancel₀ nz
    linarith only [v,w]
  let pick (x : T) := Classical.choose (sp x.val x.property)
  have pickGood (x : T) : Spoke a b c x.val l B (pick x) := Classical.choose_spec (sp x.val x.property)
  have inj : Function.Injective (fun x : T=>code (pick x)) := by
    intro x y eq
    rcases same_or_inverse (pick x) (pick y) eq with same|opp
    · exact Subtype.ext (unique (pickGood x) (same.symm ▸ pickGood y))
    · exact (disjoint (pickGood x) (opp ▸ pickGood y)).elim
  have cap := Fintype.card_le_of_injective _ inj
  change Fintype.card T≤Fintype.card Offset at cap
  simpa only [Fintype.card_coe,show Fintype.card Offset=4 by decide] using cap

#print axioms card_le_four
end Erdos132.BinarySpokes
