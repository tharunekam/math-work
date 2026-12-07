module
prelude
public import Init.Grind
public import Init.RCases

@[expose] public section
namespace Erdos41.MixedSignedProduct
open Lean.Grind
variable {K : Type} [Field K]

private theorem balance {a b z P H : K} (ha : a≠0) (hb : b≠0)
    (p : a*b=P*z) (h : a*b*z*H=a*b+a*z+b*z) :
    z*(1+P*H)=a+b+z+P := by
  have eq : (a*b)*(z*(1+P*H)-(a+b+z+P))=0 := calc
    _ = P*(a*b*z*H-(a*b+a*z+b*z))+(P*z-a*b)*(a+b) := by grind only
    _ = 0 := by rw [h,←p]; grind only
  rcases Field.of_mul_eq_zero eq with bad|good
  · rcases Field.of_mul_eq_zero bad with bad|bad
    · exact False.elim (ha bad)
    · exact False.elim (hb bad)
  · grind only

/-- Two ordinary field moments and the product with one reversed sign recover
the negative slot and the unordered pair in the positive slots. Reciprocal
moments are supplied with their denominators cleared. -/
theorem two_plus_one {a b z x y w P H : K} (ha : a≠0) (hb : b≠0)
    (hx : x≠0) (hy : y≠0) (az : a+z≠0) (bz : b+z≠0)
    (p : a*b=P*z) (q : x*y=P*w)
    (h : a*b*z*H=a*b+a*z+b*z) (j : x*y*w*H=x*y+x*w+y*w)
    (s : a+b+z=x+y+w) :
    z=w ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) := by
  have l := balance ha hb p h
  have r := balance hx hy q j
  have numerator : a+b+z+P≠0 := by
    intro bad
    have eq : (a+z)*(b+z)=0 := calc
      _ = z*(a+b+z+P)+(a*b-P*z) := by grind only
      _ = 0 := by rw [bad,p]; grind only
    exact (Field.of_mul_eq_zero eq).elim az bz
  have den : 1+P*H≠0 := by
    intro bad
    rw [bad,Semiring.mul_zero] at l
    exact numerator l.symm
  have diff : (z-w)*(1+P*H)=0 := calc
    _ = z*(1+P*H)-w*(1+P*H) := by grind only
    _ = 0 := by rw [l,r,s]; grind only
  have zw₀ := (Field.of_mul_eq_zero diff).resolve_right den
  have zw : z=w := by grind only
  have sums : a+b=x+y := by rw [zw] at s; grind only
  have prods : a*b=x*y := by rw [p,q,zw]
  have roots : (a-x)*(a-y)=0 := calc
    _ = a*((a+b)-(x+y))-(a*b-x*y) := by grind only
    _ = 0 := by rw [sums,prods]; grind only
  refine ⟨zw,?_⟩
  rcases Field.of_mul_eq_zero roots with left|right
  · left; constructor <;> grind only
  · right; constructor <;> grind only

end Erdos41.MixedSignedProduct
#print axioms Erdos41.MixedSignedProduct.two_plus_one
