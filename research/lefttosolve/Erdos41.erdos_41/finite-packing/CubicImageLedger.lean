module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Data.Int.Order
public import Init.Data.Int.Pow

@[expose] public section
namespace Erdos41.CubicImageLedger

/-- The collision count of a nondegenerate cubic over a prime field fixes
its image size after the diagonal critical inputs have been accounted for. -/
theorem image_count (p χ n₁ n₂ n₃ e : Int)
    (mass : p=n₁+2*n₂+3*n₃) (collisions : 2*n₂+6*n₃=p-χ-e) (critical : e=n₂) :
    3*(n₁+n₂+n₃)=2*p+χ := by omega

def value (a b c d z : Int) := a*z^3+b*z^2+c*z+d

def second (a b z u v : Int) := a*(3*z+2*u+v)+b

private theorem contract {x k K R : Int} (kr : 0≤k) (kk : k≤K) (rr : 0≤R)
    (hi : x*K≤R) : x*k≤R := by
  cases Int.le_total 0 x with
  | inl pos => exact Int.le_trans (Int.mul_le_mul_of_nonneg_left kk pos) hi
  | inr neg => exact Int.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg neg kr) rr

private theorem second_bound (a b c d z h u v R : Int) (hp : 0<h) (hu : h≤u) (hv : h≤v)
    (steps : -R≤value a b c d (z+u)-value a b c d z ∧
      value a b c d (z+u)-value a b c d z≤R)
    (steps' : -R≤value a b c d (z+u+v)-value a b c d (z+u) ∧
      value a b c d (z+u+v)-value a b c d (z+u)≤R) :
    -R≤second a b z u v*(h*h) ∧ second a b z u v*(h*h)≤R := by
  have ident : second a b z u v*(u*v)*(u+v)=
      (value a b c d (z+u+v)-value a b c d (z+u))*u-
      (value a b c d (z+u)-value a b c d z)*v := by unfold second value; grind
  have lo1 := Int.mul_le_mul_of_nonneg_right steps.1 (show 0≤v by omega)
  have hi1 := Int.mul_le_mul_of_nonneg_right steps.2 (show 0≤v by omega)
  have lo2 := Int.mul_le_mul_of_nonneg_right steps'.1 (show 0≤u by omega)
  have hi2 := Int.mul_le_mul_of_nonneg_right steps'.2 (show 0≤u by omega)
  have lo : -R≤second a b z u v*(u*v) := by
    apply Int.le_of_mul_le_mul_right _ (show 0<u+v by omega)
    rw [ident,Int.mul_add]; simp only [Int.neg_mul] at lo1 lo2 ⊢; omega
  have hi : second a b z u v*(u*v)≤R := by
    apply Int.le_of_mul_le_mul_right _ (show 0<u+v by omega)
    rw [ident,Int.mul_add]; simp only [Int.neg_mul] at lo1 lo2; omega
  have hh : h*h≤u*v := Int.mul_le_mul hu hv (by omega) (by omega)
  have nn := Int.mul_nonneg (show 0≤h by omega) (show 0≤h by omega)
  have bound := contract (x:=-second a b z u v) nn hh (show 0≤R by omega)
    (show -second a b z u v*(u*v)≤R by rw [Int.neg_mul]; omega)
  rw [Int.neg_mul] at bound
  exact ⟨by omega,contract nn hh (by omega) hi⟩

/-- Four arbitrary integer values of a cubic polynomial in a physical
window of diameter R force its leading coefficient to obey 3h³|a|≤2R,
where h is any positive lower bound on the three consecutive input gaps. -/
theorem leading_coefficient (a b c d z h u v w R L : Int) (hp : 0<h)
    (hu : h≤u) (hv : h≤v) (hw : h≤w)
    (y₀ : L≤value a b c d z ∧ value a b c d z≤L+R)
    (y₁ : L≤value a b c d (z+u) ∧ value a b c d (z+u)≤L+R)
    (y₂ : L≤value a b c d (z+u+v) ∧ value a b c d (z+u+v)≤L+R)
    (y₃ : L≤value a b c d (z+u+v+w) ∧ value a b c d (z+u+v+w)≤L+R) :
    -(2*R)≤3*h^3*a ∧ 3*h^3*a≤2*R := by
  have s := second_bound a b c d z h u v R hp hu hv (by omega) (by omega)
  have t := second_bound a b c d (z+u) h v w R hp hv hw (by omega) (by omega)
  have ident : a*(u+v+w)*(h*h)=second a b (z+u) v w*(h*h)-second a b z u v*(h*h) := by unfold second; grind
  have upper : a*(h*h)*(u+v+w)≤2*R := by rw [Int.mul_right_comm,ident]; omega
  have lower : (-(a*(h*h)))*(u+v+w)≤2*R := by rw [Int.neg_mul,Int.mul_right_comm,ident]; omega
  have hi := contract (x:=a*(h*h)) (show 0≤3*h by omega) (show 3*h≤u+v+w by omega) (show 0≤2*R by omega) upper
  have lo := contract (x:=-(a*(h*h))) (show 0≤3*h by omega) (show 3*h≤u+v+w by omega) (show 0≤2*R by omega) lower
  have rearrange : 3*h^3*a=a*(h*h)*(3*h) := by grind
  rw [rearrange]; rw [Int.neg_mul] at lo; omega

end Erdos41.CubicImageLedger
#print axioms Erdos41.CubicImageLedger.image_count
#print axioms Erdos41.CubicImageLedger.leading_coefficient
