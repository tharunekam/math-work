import DiamondPhysical
import DiamondBranch

namespace Erdos132.DiamondElimination
open Polynomial Finset
open scoped Classical

private theorem degree_two (l e h : ℂ) (en : e≠0) (T : Finset ℂ)
    (eq : ∀y∈T,e*y^2+l*y+h=0) : T.card≤2 := by
  classical
  let Q : ℂ[X] := C e*X^2+C l*X+C h
  have degree : Q.natDegree≤2 := by dsimp [Q];compute_degree
  have nonzero : Q≠0 := by
    intro z
    have lead : Q.coeff 2=e := by
      simp [Q,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    rw [z,coeff_zero] at lead
    exact en lead.symm
  have ev (y : ℂ) (hy : y∈T) : Q.eval y=0 := by
    simpa only [Q,eval_add,eval_mul,eval_pow,eval_X,eval_C] using eq y hy
  by_contra! large
  exact nonzero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q T ev (by omega))

theorem two_seconds (S : Finset (ℂ×ℂ)) (a b c e h : ℂ) (en : e≠0)
    (yn : ∀p∈S,p.2≠0) (zero : ∀p∈S,DiamondPhysical.diamond a b c e h p.1 p.2=0)
    (x : ℂ) : (S.filter (fun p => p.1=x)).card≤2 := by
  classical
  let T := S.filter (fun p => p.1=x)
  let f : ℂ×ℂ→ℂ := Prod.snd
  have inject : (↑T : Set (ℂ×ℂ)).InjOn f := by
    intro p hp q hq same
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) same
  have cap := degree_two (a+b*x+c/x) e h en (T.image f) (by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨inside,first⟩ := mem_filter.mp hp
    have z := zero p inside
    unfold DiamondPhysical.diamond at z
    change e*p.2^2+(a+b*x+c/x)*p.2+h=0
    rw [←first]
    calc
      _=(a+b*p.1+c/p.1+e*p.2+h/p.2)*p.2 := by
        linear_combination -(div_mul_cancel₀ h (yn p inside))
      _=0 := by rw [z,zero_mul])
  rw [card_image_of_injOn inject] at cap
  exact cap

noncomputable def num (a b c : ℂ) : ℂ[X] := C b*X^4+C a*X^2+C c

/-- The algebraic relations used by the generic and exceptional
projection branches, with denominators cleared only at actual sites. -/
theorem relations (a b c e h A B C E H x y : ℂ) (en : e≠0) (hn : h≠0) (xn : x≠0) (yn : y≠0)
    (first : DiamondPhysical.diamond a b c e h x y=0)
    (second : DiamondPhysical.diamond A B C E H (x^2) (y^2)=0) :
    let l := (DiamondBranch.line a b c).eval x
    let n := (num A B C).eval x
    let r := e*y
    let s := h/y
    let u := E/e^2
    let v := H/h^2
    l= -x*(r+s) ∧ r*s=e*h ∧ n= -x^2*(u*r^2+v*s^2) := by
  dsimp only
  unfold DiamondPhysical.diamond at first second
  refine ⟨?_,?_,?_⟩
  · simp only [DiamondBranch.line,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    calc
      _=x*(a+b*x+c/x) := by field_simp [xn] <;> ring
      _= -x*(e*y+h/y) := by linear_combination x*first
  · field_simp [yn] <;> ring
  · simp only [num,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    calc
      _=x^2*(A+B*x^2+C/x^2) := by field_simp [xn] <;> ring
      _= -x^2*(E*y^2+H/y^2) := by linear_combination x^2*second
      _= -x^2*(E/e^2*(e*y)^2+H/h^2*(h/y)^2) := by
        field_simp [en,hn,yn]
        <;> ring

end Erdos132.DiamondElimination
#print axioms Erdos132.DiamondElimination.two_seconds
#print axioms Erdos132.DiamondElimination.relations
