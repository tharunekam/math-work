import Mathlib

namespace W163.APNGluing

variable {F : Type*} [Field F]

theorem goldDerivative (h2 : (2 : F) = 0) (x a : F) :
    (x+a)^3+x^3 = a^3+a^2*x+a*x^2 := by
  linear_combination (x^3+a*x^2+a^2*x)*h2

theorem shiftDerivative (h2 : (2 : F) = 0) (x a s : F) :
    (a^3+a^2*(x+s)+a*(x+s)^2) - (a^3+a^2*x+a*x^2) = a*s*(a+s) := by
  linear_combination (a*x*s)*h2

theorem twoRoots (h2 : (2 : F) = 0) (u v a : F)
    (h : u*(u+a)=v*(v+a)) : u=v ∨ u+v=a := by
  have hz : (u+v)*(u+v+a)=0 := by
    linear_combination h+(u*v+v^2+a*v)*h2
  rcases mul_eq_zero.mp hz with hz | hz
  · left
    linear_combination hz-v*h2
  · right
    linear_combination hz-a*h2

theorem noCommonTriangle (a b s lam : F) (hab : a≠b) (hlam : lam≠0)
    (ha : s^2+a*s=lam) (hb : s^2+b*s=lam) : False := by
  have hz : (a-b)*s=0 := by linear_combination ha-hb
  have hs : s=0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)
  exact hlam (by simpa [hs] using ha.symm)

theorem uniqueShear (a b x y l m : F) (hab : a≠b)
    (ha : x^2+a*x+l=y^2+a*y+m) (hb : x^2+b*x+l=y^2+b*y+m) :
    x=y ∧ l=m := by
  have hz : (a-b)*(x-y)=0 := by linear_combination ha-hb
  have hxy : x=y := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))
  subst y
  exact ⟨rfl, by linear_combination ha⟩

theorem solveShear (a b p q : F) (hab : a≠b) :
    let x := (p-q)/(a-b)
    let l := p-x^2-a*x
    x^2+a*x+l=p ∧ x^2+b*x+l=q := by
  dsimp
  constructor
  · ring
  · have h : (a-b)*((p-q)/(a-b))=p-q := by
      field_simp [sub_ne_zero.mpr hab] <;> ring
    linear_combination -h

theorem cubeMixed (h2 : (2 : F) = 0) (x u v : F) :
    (x+u+v)^3+(x+u)^3+(x+v)^3+x^3 = u*v*(u+v) := by
  linear_combination (2*x^3+3*x^2*u+3*x^2*v+3*x*u^2+3*x*v^2+
    3*x*u*v+u^3+v^3+u^2*v+u*v^2)*h2

theorem cubeInverse (h2 : (2 : F) = 0) (b w : F) (hb : b≠0) (hw : w≠0)
    (h : b^2*w^4+b*w=0) : b*w^3=1 := by
  have hz : (b*w)*(b*w^3-1)=0 := by linear_combination h-b*w*h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hb hw))

theorem ratioSeventh (h2 : (2 : F) = 0) (r : F)
    (h : (r^3+1)*(r+1)^3=r^3) : r^7=1 := by
  linear_combination (r+1)*h-(2*r^6+3*r^5+2*r^4+2*r^3+3*r^2+2*r+1)*h2

#print axioms goldDerivative
#print axioms shiftDerivative
#print axioms twoRoots
#print axioms noCommonTriangle
#print axioms uniqueShear
#print axioms solveShear
#print axioms cubeMixed
#print axioms cubeInverse
#print axioms ratioSeventh

end W163.APNGluing
