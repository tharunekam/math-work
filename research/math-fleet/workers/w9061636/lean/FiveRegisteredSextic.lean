import FiveRegisteredIntegralRoots
import Mathlib.Data.Fintype.BigOperators

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def sextic {R : Type*} [CommRing R] (u a : R) : R[X] :=
  X^6+C (50*u)*X^3-C a*X+C (125*u^2)

@[simp] theorem sextic_eval {R : Type*} [CommRing R] (u a v : R) :
    (sextic u a).eval v=v^6+50*u*v^3-a*v+125*u^2 := by simp [sextic]

theorem polynomial_of_six_roots {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (red : R→+*k) (u a rs b : R) (r : Fin 5→R) (hi : Function.Injective r)
    (hF : ∀j, (sextic u a).eval (r j)=0) (hs : (sextic u a).eval rs=0)
    (hb : red b≠0) (hr : ∀j,red (r j)=red b) (hsmall : red rs=0) :
    sextic u a=(X-C rs)*(∏ j:Fin 5,X-C (r j)) := by
  let roots : Option (Fin 5)→R := fun j=>j.elim rs r
  have distinct (j : Fin 5) : rs≠r j := by
    intro he
    apply hb
    rw [←hr j,←he,hsmall]
  have inj : Function.Injective roots := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact False.elim (distinct j he)
    | some i =>
      cases y with
      | none => exact False.elim (distinct i he.symm)
      | some j => exact congrArg some (hi he)
  have fp := factor_at_distinct_roots (sextic u a) (by unfold sextic; monicity!) roots inj
    (by intro j; cases j with | none=>exact hs | some j=>exact hF j)
    (by simp only [Fintype.card_option,Fintype.card_fin]; unfold sextic; compute_degree!)
  rw [Fintype.prod_option] at fp
  exact fp

theorem clustered_residue {R k : Type*} [CommRing R] [Field k] [CharP k 5]
    (red : R→+*k) (r b z : R) (j : ℕ) (h : (5:R)∣r-b*z^j) (hz : red z=1) :
    red r=red b := by
  obtain ⟨e,he⟩ := h
  have eq := congrArg red he
  simp only [map_sub,map_mul,map_pow,map_ofNat,hz,one_pow,mul_one,CharP.cast_eq_zero k 5,
    zero_mul,sub_eq_zero] at eq
  exact eq

/-- The sixth root lies in the base ring. All six factors, residual
parameters, and divisibility statements refer to this one concrete ring. -/
theorem registered_full_sextic (y k : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let u := constant a (k:ℤ_[5])
    let b := betaB a
    let z := zetaB a
    ∃ (s : ℤ_[5]) (r D : Fin 5→BinaryRing a),
      sextic u (constant a a)=(X-C (constant a s))*(∏ j:Fin 5,X-C (r j)) ∧
      residue a (constant a s)=0 ∧ (∀j, residue a (r j)=residue a b) ∧
      residue a b≠0 ∧ (∀j,(z-1)*D j=r j-r 0) ∧
      (∀j,residue a (D j)=residue a b*(j.val:ZMod 5)) ∧
      (∀j,(5:BinaryRing a)∣r j-b*z^j.val) ∧
      (∀j,(sextic u (constant a a)).eval (r j)=0) := by
  let a := -12*(y:ℤ_[5])
  let u := constant a (k:ℤ_[5])
  haveI : IsDomain (BinaryRing a) := registered_integral_domain y hc
  have hu : IsUnit a := by simpa [a] using BealCM.registered_parameter_unit y hc
  obtain ⟨s,hs,hsdiv⟩ := BealCM.exceptional_branch_root (k:ℤ_[5]) a hu
  obtain ⟨r,D,inj,hF,hmod,hD,hD₀⟩ := registered_matched_roots y k hc
  have hs₀ : residue a (constant a s)=0 := by
    obtain ⟨e,he⟩ := hsdiv
    rw [residue_constant,he,map_mul,map_ofNat]
    norm_num
  have hsF : (sextic u (constant a a)).eval (constant a s)=0 := by
    have eq : s^6+50*(k:ℤ_[5])*s^3-a*s+125*(k:ℤ_[5])^2=0 := by
      simpa [BealCM.branchSextic,Polynomial.IsRoot.def] using hs
    have h := congrArg (constantHom a) eq
    simpa only [map_add,map_sub,map_mul,map_pow,map_zero,map_ofNat,constantHom_apply,sextic_eval,u] using h
  have hr (j:Fin 5) : residue a (r j)=residue a (betaB a) :=
    clustered_residue (residue a) _ _ _ j.val (hmod j) (residue_zeta a)
  have hb : residue a (betaB a)≠0 := by simpa using (hu.map (PadicInt.toZMod : ℤ_[5]→+*ZMod 5)).ne_zero
  have hf (j:Fin 5) : (sextic u (constant a a)).eval (r j)=0 := hF j
  exact ⟨s,r,D,polynomial_of_six_roots (residue a) u (constant a a) (constant a s) (betaB a)
    r inj hf hsF hb hr hs₀,hs₀,hr,hb,hD,hD₀,hmod,hf⟩

/-- The charts, both of their Frobenius-reduced equations, and the
six-root polynomial come from actual signed parameters. -/
theorem registered_scaled_model (y k : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let z := zetaB a
    let b := betaB a
    let u := constant a (k:ℤ_[5])
    ∃ (s : ℤ_[5]) (r D : Fin 5→BinaryRing a),
      (∀x,(sextic u (constant a a)).eval (r 0+(z-1)*b*x)=
        (z-1)^5*((r 0-constant a s+(z-1)*b*x)*(∏j:Fin 5,b*x-D j))) ∧
      (∀x v:ZMod 5, ((residue a b)^6*v^2=
        (residue a (r 0)-residue a (constant a s)+residue a (z-1)*residue a b*x)*
        (∏j:Fin 5,residue a b*x-residue a (D j))) ↔ v^2=x^5-x) := by
  let a := -12*(y:ℤ_[5])
  obtain ⟨s,r,D,fac,hs,hr,hb,hD,hD₀,_,_⟩ := registered_full_sextic y k hc
  refine ⟨s,r,D,?_,?_⟩
  · intro x
    rw [fac,eval_mul,eval_sub,eval_X,eval_C,eval_prod]
    simp only [eval_sub,eval_X,eval_C]
    exact normal_frey_chart _ _ _ _ _ r D hD
  · exact normalized_geometric_frey (residue a) (betaB a) (r 0) (constant a s)
      (zetaB a-1) D hb (by simp) (hr 0) hs hD₀

#print axioms registered_full_sextic
#print axioms registered_scaled_model
end
end BealCM.FiveFibre.IntegralTower
