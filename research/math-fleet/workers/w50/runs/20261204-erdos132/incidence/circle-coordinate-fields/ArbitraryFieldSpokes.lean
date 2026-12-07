import CircleFieldStep

namespace Erdos132.ArbitraryFieldSpokes
open CircleFieldStep
open scoped ComplexConjugate Classical

/-- A monic quadratic over the named field vanishes at the site. -/
def QuadraticOver (K : IntermediateField ℚ ℂ) (p : ℂ) : Prop :=
  ∃u v : K,p^2+(u:ℂ)*p+(v:ℂ)=0

private theorem val_eq (p x : ℂ) : value p x=(p-x)*conj (p-x) := by
  rw [value,dist_eq_norm,Complex.sq_norm,Complex.mul_conj]

private theorem normalize (K : IntermediateField ℚ ℂ) (p a b c : ℂ) (an:a≠0)
    (ka:a∈K) (kb:b∈K) (kc:c∈K) (eq:a*p^2+b*p+c=0) : QuadraticOver K p := by
  refine ⟨⟨b/a,K.div_mem kb ka⟩,⟨c/a,K.div_mem kc ka⟩,?_⟩
  change p^2+(b/a)*p+c/a=0
  field_simp [an] <;> linear_combination eq

/-- Two old-valued ranges to any two distinct known sites place the
new site in a quadratic extension. No noncollinearity is required. -/
theorem two_old (K : IntermediateField ℚ ℂ) (p x y : ℂ) (ne:x≠y)
    (kx:x∈K) (ky:y∈K) (cx:conj x∈K) (cy:conj y∈K)
    (dx:value p x∈K) (dy:value p y∈K) : QuadraticOver K p := by
  let a := conj y-conj x
  let v := y-x
  let g := value p x-value p y-x*conj x+y*conj y
  let b := -(g-v*conj x+a*x)
  let c := x*(g-v*conj x)+value p x*v
  have an:a≠0 := sub_ne_zero.mpr (fun e => ne.symm ((starRingEnd ℂ).injective e))
  have ka:a∈K := K.sub_mem cy cx
  have kv:v∈K := K.sub_mem ky kx
  have kg:g∈K := K.add_mem (K.sub_mem (K.sub_mem dx dy) (K.mul_mem kx cx)) (K.mul_mem ky cy)
  apply normalize K p a b c an ka (K.neg_mem (K.add_mem (K.sub_mem kg (K.mul_mem kv cx)) (K.mul_mem ka kx)))
    (K.add_mem (K.mul_mem kx (K.sub_mem kg (K.mul_mem kv cx))) (K.mul_mem dx kv))
  dsimp only [a,b,c,g,v]
  simp only [val_eq,map_sub]
  ring

/-- A repeated range gives a nonzero-slope affine formula for the
conjugate. It can be combined with any one known squared range. -/
theorem bisector (K : IntermediateField ℚ ℂ) (p x y : ℂ) (ne:x≠y)
    (kx:x∈K) (ky:y∈K) (cx:conj x∈K) (cy:conj y∈K) (hit:value p x=value p y) :
    ∃u v : K,u≠0 ∧ conj p=(u:ℂ)*p+(v:ℂ) := by
  let u := -(conj y-conj x)/(y-x)
  let v := (y*conj y-x*conj x)/(y-x)
  have dny : y-x≠0 := sub_ne_zero.mpr ne.symm
  have nc : conj y-conj x≠0 := sub_ne_zero.mpr (fun e => ne.symm ((starRingEnd ℂ).injective e))
  have un : u≠0 := div_ne_zero (neg_ne_zero.mpr nc) dny
  refine ⟨⟨u,K.div_mem (K.neg_mem (K.sub_mem cy cx)) (K.sub_mem ky kx)⟩,
    ⟨v,K.div_mem (K.sub_mem (K.mul_mem ky cy) (K.mul_mem kx cx)) (K.sub_mem ky kx)⟩,?_,?_⟩
  · intro zero
    exact un (congrArg ((↑) : K→ℂ) zero)
  · change conj p=u*p+v
    dsimp only [u,v]
    simp only [val_eq,map_sub] at hit
    field_simp [dny]
    <;> linear_combination hit

/-- The simultaneous circle and bisector constraint forces the same
quadratic exceptional extension even when the known range is to a
third, unrelated site. -/
theorem old_and_repeated (K : IntermediateField ℚ ℂ) (p x : ℂ) (kx:x∈K) (cx:conj x∈K)
    (dx:value p x∈K) {u v:K} (un:u≠0) (affine:conj p=(u:ℂ)*p+(v:ℂ)) : QuadraticOver K p := by
  let a : ℂ := u
  let b : ℂ := (v:ℂ)-conj x-x*(u:ℂ)
  let c : ℂ := x*conj x-x*(v:ℂ)-value p x
  have an : a≠0 := fun eq => un ((algebraMap K ℂ).injective (eq.trans (map_zero _).symm))
  apply normalize K p a b c an u.property (K.sub_mem (K.sub_mem v.property cx) (K.mul_mem kx u.property))
    (K.sub_mem (K.sub_mem (K.mul_mem kx cx) (K.mul_mem kx v.property)) dx)
  dsimp only [a,b,c]
  rw [val_eq,map_sub,affine]
  ring

end Erdos132.ArbitraryFieldSpokes
#print axioms Erdos132.ArbitraryFieldSpokes.two_old
#print axioms Erdos132.ArbitraryFieldSpokes.bisector
#print axioms Erdos132.ArbitraryFieldSpokes.old_and_repeated
