import Mathlib

namespace Erdos132.TraceDoubling

open Polynomial
open scoped Polynomial Classical

section Field
variable {F : Type*} [Field F] [CharZero F]

def doubled (σ : F →+* F) (u : F) : Prop := σ u=u^2-2

omit [CharZero F] in
private theorem quadratic_zero {a b c x y z : F} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have left : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx-hy
  have right : (x-z)*(a*(x+z)+b)=0 := by linear_combination hx-hz
  have lp := (mul_eq_zero.mp left).resolve_left (sub_ne_zero.mpr xy)
  have rp := (mul_eq_zero.mp right).resolve_left (sub_ne_zero.mpr xz)
  have diff : (y-z)*a=0 := by linear_combination lp-rp
  have az := (mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr yz)
  have bz : b=0 := by simpa [az] using lp
  exact ⟨az,bz,by simpa [az,bz] using hx⟩

theorem affine_identity (σ : F →+* F) {a b x y z : F} (an : a≠0)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hx : doubled σ x) (hy : doubled σ y) (hz : doubled σ z)
    (ex : doubled σ (a*x+b)) (ey : doubled σ (a*y+b)) (ez : doubled σ (a*z+b)) :
    a=1 ∧ b=0 := by
  have relation (t : F) (ht : doubled σ t) (target : doubled σ (a*t+b)) :
      (a^2-σ a)*t^2+(2*a*b)*t+(b^2-2+2*σ a-σ b)=0 := by
    change σ t=t^2-2 at ht
    change σ (a*t+b)=(a*t+b)^2-2 at target
    rw [map_add,map_mul,ht] at target
    linear_combination -target
  obtain ⟨_lead,middle,last⟩ := quadratic_zero xy xz yz (relation x hx ex)
    (relation y hy ey) (relation z hz ez)
  have bz : b=0 := (mul_eq_zero.mp middle).resolve_left (mul_ne_zero (by norm_num) an)
  rw [bz,map_zero] at last
  have product : (2:F)*(σ a-1)=0 := by linear_combination last
  have fixed : σ a=1 := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (by norm_num))
  exact ⟨σ.injective (fixed.trans σ.map_one.symm),bz⟩

theorem at_most_two (σ : F →+* F) (S : Finset F) {a b : F}
    (an : a≠0) (different : ¬(a=1 ∧ b=0)) (hit : ∀x∈S,doubled σ x ∧ doubled σ (a*x+b)) :
    S.card≤2 := by
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp big
  exact different (affine_identity σ an xy xz yz (hit x hx).1 (hit y hy).1 (hit z hz).1
    (hit x hx).2 (hit y hy).2 (hit z hz).2)

def spoke (a b c x : F) : F := a+b*x+c/x

noncomputable def equation (σ : F→+*F) (a b c : F) : F[X] :=
  C (b^2-σ b)*X^4 + C (2*a*b)*X^3 + C (a^2+2*b*c-2-σ a)*X^2 +
  C (2*a*c)*X + C (c^2-σ c)

theorem equation_nonzero (σ : F→+*F) {a b c : F} (ha : a≠0) (hb : b≠0) :
    equation σ a b c≠0 := by
  intro zero
  have cubic := congrArg (fun p : F[X] => p.coeff 3) zero
  have nz : (2:F)*a*b≠0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hb
  have coefficient : (equation σ a b c).coeff 3 = 2*a*b := by
    simp only [equation, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  exact nz (coefficient.symm.trans (cubic.trans (coeff_zero 3)))

theorem equation_root (σ : F→+*F) {a b c x : F} (xn : x≠0)
    (square : σ x=x^2) (hit : doubled σ (spoke a b c x)) : (equation σ a b c).IsRoot x := by
  change σ (a+b*x+c/x)=(a+b*x+c/x)^2-2 at hit
  rw [map_add,map_add,map_mul,map_div₀,square] at hit
  change Polynomial.eval x (equation σ a b c)=0
  simp only [equation,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  have left : x^2*(σ a+σ b*x^2+σ c/(x^2))=σ a*x^2+σ b*x^4+σ c := by
    field_simp [xn]
  have right : x^2*((a+b*x+c/x)^2-2)=(a*x+b*x^2+c)^2-2*x^2 := by
    field_simp [xn]
  have cleared : σ a*x^2+σ b*x^4+σ c=(a*x+b*x^2+c)^2-2*x^2 := by
    rw [←left,←right,hit]
  linear_combination -cleared

theorem at_most_four (σ : F→+*F) (S : Finset F) {a b c : F} (ha : a≠0) (hb : b≠0)
    (sites : ∀x∈S,x≠0 ∧ σ x=x^2 ∧ doubled σ (spoke a b c x)) : S.card≤4 := by
  have roots : S.val⊆(equation σ a b c).roots := by
    intro x hx
    obtain ⟨xn,sq,hit⟩ := sites x hx
    exact (Polynomial.mem_roots (equation_nonzero σ ha hb)).mpr (equation_root σ xn sq hit)
  have count := Polynomial.card_le_degree_of_subset_roots roots
  have degree : (equation σ a b c).natDegree≤4 := by
    unfold equation
    compute_degree
  exact count.trans degree

omit [CharZero F] in
theorem sharp_pair {X Y : F} (third : X^2+X*Y+Y^2=3) :
    1-(X+Y)^2+(X+Y)*X=X^2-2 ∧ 1-(X+Y)^2+(X+Y)*Y=Y^2-2 := by
  constructor <;> linear_combination -third

#print axioms affine_identity
#print axioms at_most_two
#print axioms equation_nonzero
#print axioms equation_root
#print axioms at_most_four
#print axioms sharp_pair

end Field
end Erdos132.TraceDoubling
