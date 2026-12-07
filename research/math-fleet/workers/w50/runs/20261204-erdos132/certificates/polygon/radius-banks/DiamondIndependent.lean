import DiamondPairEquations

namespace Erdos132.DiamondIndependent
open Finset Polynomial
open scoped Classical

/-- Two independent diamond equations, one inhomogeneous and one
homogeneous with nonzero coefficients in the second coordinate,
have at most four ordered solutions off the coordinate axes. -/
theorem four (S : Finset (ℂ×ℂ)) (a b c e h B C₀ E H : ℂ)
    (an : a≠0) (bn : b≠0) (cn : c≠0) (en : e≠0) (hn : h≠0) (side : E≠0 ∨ H≠0)
    (nz : ∀p∈S,p.1≠0 ∧ p.2≠0)
    (first : ∀p∈S,DiamondPhysical.diamond a b c e h p.1 p.2=0)
    (second : ∀p∈S,DiamondPhysical.diamond 0 B C₀ E H p.1 p.2=0) : S.card≤4 := by
  classical
  let L := DiamondBranch.line a b c
  let D := DiamondBranch.line 0 B C₀
  let u := E/e
  let v := H/h
  let d := e*h
  have evals (x y : ℂ) (hit : (x,y)∈S) :
      L.eval x= -x*(e*y+h/y) ∧ D.eval x= -x*(u*(e*y)+v*(h/y)) ∧ (e*y)*(h/y)=d := by
    obtain ⟨xn,yn⟩ := nz (x,y) hit
    have f := first (x,y) hit
    have g := second (x,y) hit
    change a+b*x+c/x+e*y+h/y=0 at f
    change 0+B*x+C₀/x+E*y+H/y=0 at g
    refine ⟨?_,?_,?_⟩
    · calc
        _=x*(a+b*x+c/x) := by simp [L,DiamondBranch.line]; field_simp [xn] <;> ring
        _=_ := by linear_combination x*f
    · calc
        _=x*(B*x+C₀/x) := by simp [D,DiamondBranch.line]; field_simp [xn] <;> ring
        _= -x*(E*y+H/y) := by linear_combination x*g
        _=_ := by dsimp [u,v]; field_simp [en,hn,yn] <;> ring
    · dsimp [d]
      field_simp [yn] <;> ring
  let I := S.image Prod.fst
  have bound (Q:ℂ[X]) {k:ℕ} (qn:Q≠0) (degree:Q.natDegree≤k)
      (zero:∀p∈S,Q.eval p.1=0) : I.card≤k := by
    by_contra! large
    apply qn
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q I _ (by omega)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact zero p hp
  by_cases same : u=v
  · have un : u≠0 := by
      rcases side with left|right
      · exact div_ne_zero left en
      · rw [same]
        exact div_ne_zero right hn
    let Q : ℂ[X] := D-C u*L
    have qn : Q≠0 := by
      intro z
      have grad : Q.derivative.eval 0= -u*a := by
        simp [Q,D,L,DiamondBranch.line,derivative_mul,derivative_pow]
        <;> ring
      rw [z,derivative_zero,eval_zero] at grad
      exact mul_ne_zero (neg_ne_zero.mpr un) an grad.symm
    have degree : Q.natDegree≤2 := by
      dsimp [Q,D,L,DiamondBranch.line]
      compute_degree
    have ib : I.card≤2 := by
      apply bound Q qn degree
      rintro ⟨x,y⟩ hit
      obtain ⟨l,n,_⟩ := evals x y hit
      simp only [Q,eval_sub,eval_mul,eval_C,n,l,←same]
      ring
    have two (x : ℂ) := DiamondElimination.two_seconds S a b c e h en
      (fun p hp => (nz p hp).2) first x
    have count : S.card≤2*I.card := card_le_mul_card_image_of_maps_to
      (fun p hp => mem_image_of_mem Prod.fst (show p∈S from hp)) 2 (fun x _ => two x)
    omega
  · let J : ℂ[X] := C 2*D-C (u+v)*L
    let W : ℂ[X] := C (u-v)
    let G := DiamondBranch.branch a b c d
    let P : ℂ[X] := J^2-W^2*G
    have wn : W≠0 := C_ne_zero.mpr (sub_ne_zero.mpr same)
    obtain ⟨z,root⟩ := DiamondBranch.simple a b c d an bn cn (mul_ne_zero en hn)
    have pn : P≠0 := DiamondBranch.difference_ne wn (show rootMultiplicity z G=1 from root)
    have degree : P.natDegree≤4 := by
      dsimp [P,J,W,G,L,D,DiamondBranch.branch,DiamondBranch.line]
      compute_degree
    have sign (x y : ℂ) (hit : (x,y)∈S) :
        J.eval x= -(x*(u-v))*(e*y-h/y) := by
      obtain ⟨l,n,_⟩ := evals x y hit
      simp only [J,eval_sub,eval_mul,eval_C,n,l]
      ring
    have ib : I.card≤4 := by
      apply bound P pn degree
      rintro ⟨x,y⟩ hit
      obtain ⟨l,_,prod⟩ := evals x y hit
      have ge : G.eval x=x^2*(e*y-h/y)^2 := by
        change ((L^2-C (4*d)*X^2) : ℂ[X]).eval x=_
        simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,l,←prod]
        ring
      simp only [P,W,eval_sub,eval_mul,eval_pow,eval_C,sign x y hit,ge]
      ring
    have inj : (↑S : Set (ℂ×ℂ)).InjOn Prod.fst := by
      rintro ⟨x,s⟩ hs ⟨y,t⟩ ht eq
      change x=y at eq
      subst y
      have nx := (nz (x,s) hs).1
      have sums : e*s+h/s=e*t+h/t := by
        apply mul_left_cancel₀ (neg_ne_zero.mpr nx)
        exact (evals x s hs).1.symm.trans (evals x t ht).1
      have diffs : e*s-h/s=e*t-h/t := by
        apply mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero nx (sub_ne_zero.mpr same)))
        exact (sign x s hs).symm.trans (sign x t ht)
      have close : e*s=e*t := by linear_combination (1/2:ℂ)*sums+(1/2:ℂ)*diffs
      exact Prod.ext rfl (mul_left_cancel₀ en close)
    rw [←card_image_of_injOn inj]
    exact ib

/-- Symmetry of the coordinates permits any nonzero coefficient in
the homogeneous equation. -/
theorem four_any (S : Finset (ℂ×ℂ)) (a b c e h B C₀ E H : ℂ)
    (an : a≠0) (bn : b≠0) (cn : c≠0) (en : e≠0) (hn : h≠0)
    (nontrivial : (B≠0 ∨ C₀≠0) ∨ (E≠0 ∨ H≠0))
    (nz : ∀p∈S,p.1≠0 ∧ p.2≠0)
    (first : ∀p∈S,DiamondPhysical.diamond a b c e h p.1 p.2=0)
    (second : ∀p∈S,DiamondPhysical.diamond 0 B C₀ E H p.1 p.2=0) : S.card≤4 := by
  classical
  rcases nontrivial with old|newSide
  · have inject : Function.Injective (@Prod.swap ℂ ℂ) := by
      intro t u eq
      exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
    rw [←card_image_of_injective S inject]
    apply four _ a e h b c E H B C₀ an en hn bn cn old
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact ⟨(nz p hp).2,(nz p hp).1⟩
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      have eq := first p hp
      unfold DiamondPhysical.diamond at eq
      change a+e*p.2+h/p.2+b*p.1+c/p.1=0
      linear_combination eq
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      have eq := second p hp
      unfold DiamondPhysical.diamond at eq
      change 0+E*p.2+H/p.2+B*p.1+C₀/p.1=0
      linear_combination eq
  · exact four S a b c e h B C₀ E H an bn cn en hn newSide nz first second

end Erdos132.DiamondIndependent
#print axioms Erdos132.DiamondIndependent.four
#print axioms Erdos132.DiamondIndependent.four_any
