import FiveIntegralSmoothCharts

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- Every factor in the integral affine chart is normalized by the same
unit b. In particular b^6, as well as lambda^5, is the exact generic multiplier. -/
theorem normalized_branch_evaluation {R : Type*} [CommRing R] (u a r₀ rs lambda b bi : R)
    (r D : Fin 5→R) (hbi : b*bi=1) (hc : ∀j,lambda*D j=r j-r₀)
    (hfac : sextic u a=(X-C rs)*∏j:Fin 5,X-C (r j)) (x : R) :
    (sextic u a).eval (r₀+lambda*b*x)=lambda^5*b^6*(affineBranch ((r₀-rs)*bi) lambda (fun j=>D j*bi)).eval x := by
  rw [hfac,eval_mul,eval_sub,eval_X,eval_C,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  rw [normal_frey_chart rs r₀ lambda b x r D hc]
  have root (j:Fin 5) : b*x-D j=b*(x-D j*bi) := by linear_combination (D j)*hbi
  have sep : r₀-rs+lambda*b*x=b*((r₀-rs)*bi+lambda*x) := by linear_combination -(r₀-rs)*hbi
  simp_rw [root]
  rw [Finset.prod_mul_distrib,sep]
  simp [affineBranch,eval_prod]
  <;> ring

/-- In the fraction field and over its algebraic extensions, the five
finite factors are pairwise distinct and are disjoint from the sixth
branch. This gives the needed nonzero derivative at every finite branch. -/
theorem derivative_nonsingular {K : Type*} [Field K] (A lambda : K) (E : Fin 5→K)
    (hλ : lambda≠0) (hi : Function.Injective E) (hsep : ∀j,A+lambda*E j≠0)
    (x : K) (hx : (affineBranch A lambda E).eval x=0) :
    (affineBranch A lambda E).derivative.eval x≠0 := by
  classical
  let P : K[X] := ∏j:Fin 5,X-C (E j)
  have hp : (A+lambda*x)*P.eval x=0 := by simpa [affineBranch,P] using hx
  have deriv : (affineBranch A lambda E).derivative.eval x=
      lambda*P.eval x+(A+lambda*x)*P.derivative.eval x := by
    change (((C A+C lambda*X)*P).derivative).eval x=_
    simp [derivative_mul]
  rw [deriv]
  rcases mul_eq_zero.mp hp with ha|hr
  · have nz : P.eval x≠0 := by
      simp only [P,eval_prod,eval_sub,eval_X,eval_C]
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      apply sub_ne_zero.mpr
      intro h
      exact hsep j (h ▸ ha)
    simpa [ha,hλ,nz]
  · have hzero : (∏j:Fin 5,x-E j)=0 := by simpa [P,eval_prod] using hr
    obtain ⟨j,_,hh⟩ := Finset.prod_eq_zero_iff.mp hzero
    obtain rfl := sub_eq_zero.mp hh
    let V : Finset (Fin 5) := Finset.univ.erase j
    let M : K[X] := ∏i∈V,X-C (E i)
    have fact : P=(X-C (E j))*M := (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hm : M.eval (E j)≠0 := by
      simp only [M,eval_prod,eval_sub,eval_X,eval_C]
      apply Finset.prod_ne_zero_iff.mpr
      intro l hl
      exact sub_ne_zero.mpr (fun e=>(Finset.mem_erase.mp hl).1 (hi e).symm)
    have d : P.derivative.eval (E j)=M.eval (E j) := by rw [fact]; simp [derivative_mul]
    simpa [hr,d,hm,hsep j]

theorem affine_nonsingular {K : Type*} [Field K] (h₂ : (2:K)≠0)
    (A lambda : K) (E : Fin 5→K) (hλ : lambda≠0) (hi : Function.Injective E)
    (hsep : ∀j,A+lambda*E j≠0) (x v : K) (he : v^2=(affineBranch A lambda E).eval x) :
    (affineBranch A lambda E).derivative.eval x≠0 ∨ 2*v≠0 := by
  by_cases hv : v=0
  · left
    apply derivative_nonsingular A lambda E hλ hi hsep
    simpa [hv] using he.symm
  · exact Or.inr (mul_ne_zero h₂ hv)

theorem infinity_nonsingular_at_zero {K : Type*} [Field K] (h₂ : (2:K)≠0)
    (A lambda : K) (E : Fin 5→K) (hλ : lambda≠0) (s : K) (hs : s^2=(infinityBranch A lambda E).eval 0) :
    2*s≠0 := by
  apply mul_ne_zero h₂
  intro eq
  have hz : (0:K)=lambda := by simpa [eq,infinityBranch,eval_prod] using hs
  exact hλ hz.symm

#print axioms normalized_branch_evaluation
#print axioms affine_nonsingular
#print axioms infinity_nonsingular_at_zero
end
end BealCM.FiveFibre.IntegralTower
