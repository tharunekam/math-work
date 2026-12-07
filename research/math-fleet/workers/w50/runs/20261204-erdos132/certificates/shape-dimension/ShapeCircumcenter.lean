import ShapeLineCircle

namespace Erdos132.ShapeField

private theorem posNorm (a b : ℝ) (not_both : a≠0 ∨ b≠0) : 0<a^2+b^2 := by
  rcases not_both with h | h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg b]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg a]

private theorem subApart {p q : Site} (ne : p≠q) : p.1-q.1≠0 ∨ p.2-q.2≠0 := by
  by_contra! same
  exact ne (Prod.ext (sub_eq_zero.mp same.1) (sub_eq_zero.mp same.2))

/-- Three distinct centers in K do not have a common spoke length to a point
outside K². In contrast to line–circle intersection, square closure is not needed. -/
theorem three_equal {K : Subfield ℝ} {x p q r : Site}
    (hp : rationalOver K p) (hq : rationalOver K q) (hr : rationalOver K r)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (eq1 : lengthSq x q=lengthSq x p) (eq2 : lengthSq x r=lengthSq x p) :
    rationalOver K x := by
  let a := q.1-p.1
  let b := q.2-p.2
  let c := r.1-p.1
  let d := r.2-p.2
  let X := x.1-p.1
  let Y := x.2-p.2
  let U := a^2+b^2
  let V := c^2+d^2
  let det := a*d-b*c
  have h1 : 2*X*a+2*Y*b=U := by
    dsimp only [X,Y,U,a,b]
    unfold lengthSq at eq1
    linear_combination -eq1
  have h2 : 2*X*c+2*Y*d=V := by
    dsimp only [X,Y,V,c,d]
    unfold lengthSq at eq2
    linear_combination -eq2
  have hx : 2*det*X=U*d-V*b := by dsimp only [det]; linear_combination d*h1-b*h2
  have hy : 2*det*Y=a*V-c*U := by dsimp only [det]; linear_combination a*h2-c*h1
  have Upos : 0<U := posNorm _ _ (subApart pq.symm)
  have Vpos : 0<V := posNorm _ _ (subApart pr.symm)
  have Qpos : 0<(a-c)^2+(b-d)^2 := by
    have hh := posNorm _ _ (subApart qr)
    dsimp only [a,c,b,d]
    convert hh using 1 <;> ring
  have ident : (U*d-V*b)^2+(a*V-c*U)^2=U*V*((a-c)^2+(b-d)^2) := by dsimp [U,V]; ring
  have detNe : det≠0 := by
    intro bad
    have zero₁ : U*d-V*b=0 := by rw [←hx,bad];ring
    have zero₂ : a*V-c*U=0 := by rw [←hy,bad];ring
    rw [zero₁,zero₂] at ident
    nlinarith only [ident,mul_pos (mul_pos Upos Vpos) Qpos]
  have ha : a∈K := K.sub_mem hq.1 hp.1
  have hb : b∈K := K.sub_mem hq.2 hp.2
  have hc : c∈K := K.sub_mem hr.1 hp.1
  have hd : d∈K := K.sub_mem hr.2 hp.2
  have hU : U∈K := K.add_mem (K.pow_mem ha 2) (K.pow_mem hb 2)
  have hV : V∈K := K.add_mem (K.pow_mem hc 2) (K.pow_mem hd 2)
  have hdK : det∈K := K.sub_mem (K.mul_mem ha hd) (K.mul_mem hb hc)
  have two : (2:ℝ)∈K := by exact_mod_cast K.natCast_mem 2
  have den : 2*det≠0 := mul_ne_zero (by norm_num) detNe
  have hX : X∈K := by
    have e : X=(U*d-V*b)/(2*det) := (eq_div_iff_mul_eq den).mpr (by simpa only [mul_comm X (2*det)] using hx)
    rw [e]
    exact K.div_mem (K.sub_mem (K.mul_mem hU hd) (K.mul_mem hV hb)) (K.mul_mem two hdK)
  have hY : Y∈K := by
    have e : Y=(a*V-c*U)/(2*det) := (eq_div_iff_mul_eq den).mpr (by simpa only [mul_comm Y (2*det)] using hy)
    rw [e]
    exact K.div_mem (K.sub_mem (K.mul_mem ha hV) (K.mul_mem hc hU)) (K.mul_mem two hdK)
  constructor
  · simpa only [X,sub_add_cancel] using K.add_mem hX hp.1
  · simpa only [Y,sub_add_cancel] using K.add_mem hY hp.2

#print axioms three_equal

end Erdos132.ShapeField
