import FiveGenericSmoothCharts

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The generic-fibre branch hypotheses are consequences of the explicit
residue labels. The finite branch points are distinct because they reduce
to different residue classes, and the sixth factor is one at all five. -/
theorem branch_smooth_after_embedding {R K : Type*} [CommRing R] [Field K]
    (red : R→+*ZMod 5) (f : R→+*K) (inj : Function.Injective f)
    (A lambda : R) (E : Fin 5→R) (hA : red A=1) (hλ₀ : red lambda=0) (hλ : lambda≠0)
    (hE : ∀j,red (E j)=(j.val:ZMod 5)) :
    (∀x v:K, v^2=(affineBranch (f A) (f lambda) (fun j=>f (E j))).eval x →
      (affineBranch (f A) (f lambda) (fun j=>f (E j))).derivative.eval x≠0 ∨ 2*v≠0) ∧
    (∀s:K, s^2=(infinityBranch (f A) (f lambda) (fun j=>f (E j))).eval 0 → 2*s≠0) := by
  have h2R : (2:R)≠0 := by
    intro eq
    have e := congrArg red eq
    norm_num at e
  have h₂ : (2:K)≠0 := by simpa only [map_ofNat,map_zero] using inj.ne h2R
  have nz : f lambda≠0 := by simpa only [map_zero] using inj.ne hλ
  have distinct : Function.Injective (fun j=>f (E j)) := by
    intro i j he
    have hh := congrArg red (inj he)
    rw [hE,hE] at hh
    have digit (l:Fin 5) : (l.val:ZMod 5)=(show ZMod 5 from l) := by fin_cases l <;> decide
    simpa only [digit] using hh
  have sep (j:Fin 5) : f A+f lambda*f (E j)≠0 := by
    intro he
    have hbase : A+lambda*E j=0 := inj (by simpa only [map_add,map_mul,map_zero] using he)
    have hh := congrArg red hbase
    simpa [hA,hλ₀] using hh
  exact ⟨affine_nonsingular h₂ _ _ _ nz distinct sep,infinity_nonsingular_at_zero h₂ _ _ _ nz⟩

/-- For every registered pair, the same integral equations supply the
generic double cover and the smooth affine and infinity charts after any
generic field embedding. Both reductions are identities of polynomials. -/
theorem registered_good_chart_equations (y k : ℤ) (hc : y^4%25=11 ∨ y^4%25=21)
    {K : Type*} [Field K] (f : BinaryRing (-12*(y:ℤ_[5]))→+*K) (inj : Function.Injective f) :
    let a := -12*(y:ℤ_[5])
    let b := betaB a
    let lambda := zetaB a-1
    let u := constant a (k:ℤ_[5])
    ∃ (r₀ A : BinaryRing a) (E : Fin 5→BinaryRing a),
      (∀x,(sextic u (constant a a)).eval (r₀+lambda*b*x)=lambda^5*b^6*(affineBranch A lambda E).eval x) ∧
      (affineBranch A lambda E).map (residue a)=X^5-X ∧
      (infinityBranch A lambda E).map (residue a)=X-X^5 ∧
      (∀x v:K,v^2=(affineBranch (f A) (f lambda) (fun j=>f (E j))).eval x →
        (affineBranch (f A) (f lambda) (fun j=>f (E j))).derivative.eval x≠0 ∨ 2*v≠0) ∧
      (∀s:K,s^2=(infinityBranch (f A) (f lambda) (fun j=>f (E j))).eval 0 → 2*s≠0) := by
  let a := -12*(y:ℤ_[5])
  have ha : IsUnit a := by simpa [a] using BealCM.registered_parameter_unit y hc
  obtain ⟨s,r,D,fac,hs,hr,_,hD,he,_,_⟩ := registered_full_sextic y k hc
  obtain ⟨bi,hbi⟩ := inverse_beta a ha
  let A := (r 0-constant a s)*bi
  let E := fun j=>D j*bi
  let lambda := zetaB a-1
  have hri := congrArg (residue a) hbi
  simp only [map_mul,map_one] at hri
  have hA : residue a A=1 := by rw [A,map_mul,map_sub,hr,hs,sub_zero,hri]
  have hE (j:Fin 5) : residue a (E j)=(j.val:ZMod 5) := by
    rw [E,map_mul,he]
    calc _=(residue a (betaB a)*residue a bi)*(j.val:ZMod 5) := by ring
         _=_ := by rw [hri,one_mul]
  have hλ₀ : residue a lambda=0 := by simp [lambda]
  obtain ⟨af,inf⟩ := reduced_chart_polynomials (residue a) A lambda E hA hλ₀ hE
  exact ⟨r 0,A,E,normalized_branch_evaluation _ _ _ _ _ _ _ r D hbi hD fac,af,inf,
    branch_smooth_after_embedding (residue a) f inj A lambda E hA hλ₀
      (sub_ne_zero.mpr (registered_zeta_ne_one y hc)) hE⟩

#print axioms registered_good_chart_equations
end
end BealCM.FiveFibre.IntegralTower
