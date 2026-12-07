import TraceGalois
import DiamondPhysical
import Mathlib

namespace Erdos132.DiamondSemilinear
open scoped Classical

/-- Extend a coefficient automorphism to an injective additive map of
the ambient complex vector space by acting on finite basis coordinates.
Only semilinearity for scalars inside the cyclotomic field is required. -/
theorem lift (K : IntermediateField ℚ ℂ) (σ : K≃ₐ[ℚ]K) :
    ∃f : ℂ→+ℂ, Function.Injective f ∧
      ∀(c : K) (z : ℂ),f ((c : ℂ)*z)=((σ c : K) : ℂ)*f z := by
  classical
  let B := Module.Free.chooseBasis K ℂ
  let g (z : ℂ) := B.repr.symm ((B.repr z).mapRange σ (map_zero _))
  have coordinate (z : ℂ) (i : Module.Free.ChooseBasisIndex K ℂ) :
      B.repr (g z) i=σ (B.repr z i) := by
    simp only [g,LinearEquiv.apply_symm_apply,Finsupp.mapRange_apply]
  have zero : g 0=0 := by
    apply B.repr.injective
    ext i
    simp only [coordinate,map_zero,Finsupp.zero_apply]
  have additive (z w : ℂ) : g (z+w)=g z+g w := by
    apply B.repr.injective
    ext i
    simp only [coordinate,map_add,Finsupp.add_apply]
  let f : ℂ→+ℂ := { toFun := g, map_zero' := zero, map_add' := additive }
  refine ⟨f,?_,?_⟩
  · intro x y eq
    apply B.repr.injective
    ext i
    apply σ.injective
    exact (coordinate x i).symm.trans
      ((congrArg (fun u : ℂ => B.repr u i) eq).trans (coordinate y i))
  · intro c z
    change g (c • z)=σ c • g z
    apply B.repr.injective
    ext i
    simp only [coordinate,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]

/-- An ordinary physical grid can therefore be doubled with five
nonzero transformed coefficients, even when the original coefficients
have arbitrary transcendence degree over the rationals. -/
theorem powered {m k : ℕ} [NeZero m] {ζ : ℂ} (prim : IsPrimitiveRoot ζ m)
    (coprime : Nat.Coprime k m) (small : k<m)
    (A B C E H : ℂ) (an : A≠0) (bn : B≠0) (cn : C≠0) (en : E≠0) (hn : H≠0) :
    ∃A' B' C' E' H' : ℂ,A'≠0 ∧ B'≠0 ∧ C'≠0 ∧ E'≠0 ∧ H'≠0 ∧
      ∀x y : ℂ,x^m=1 → y^m=1 → DiamondPhysical.diamond A B C E H x y=0 →
        DiamondPhysical.diamond A' B' C' E' H' (x^k) (y^k)=0 := by
  classical
  let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have int : IsIntegral ℚ ζ := (prim.isIntegral (NeZero.pos m)).tower_top
  letI cyc : IsCyclotomicExtension {m} ℚ K := by
    change IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic]
    exact prim.adjoin_isCyclotomicExtension ℚ
  letI fin : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  letI nf : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨σ,action⟩ := TraceGalois.exists_power m k K coprime small
  obtain ⟨f,inj,scalar⟩ := lift K σ
  have keep {z : ℂ} (nz : z≠0) : f z≠0 := fun eq => nz (inj (eq.trans f.map_zero.symm))
  refine ⟨f A,f B,f C,f E,f H,keep an,keep bn,keep cn,keep en,keep hn,?_⟩
  have scaled (z x : ℂ) (root : x^m=1) : f (z*x)=f z*x^k := by
    have member : x∈K := by
      obtain ⟨i,_,rfl⟩ := prim.eq_pow_of_pow_eq_one root
      exact K.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
    let X : K := ⟨x,member⟩
    have xr : X^m=1 := by
      apply (algebraMap K ℂ).injective
      rw [map_pow,map_one]
      exact root
    have acted : ((σ X : K) : ℂ)=x^k := by
      rw [action X xr]
      exact map_pow (algebraMap K ℂ) X k
    calc
      f (z*x)=f ((X : ℂ)*z) := congrArg f (mul_comm z x)
      _=((σ X : K) : ℂ)*f z := scalar X z
      _=f z*x^k := by rw [acted,mul_comm]
  have divided (z x : ℂ) (root : x^m=1) : f (z/x)=f z/x^k := by
    have invRoot : (x⁻¹)^m=1 := by rw [inv_pow,root,inv_one]
    simpa only [div_eq_mul_inv,inv_pow] using scaled z x⁻¹ invRoot
  intro x y xr yr eq
  have transformed := congrArg f eq
  simpa only [DiamondPhysical.diamond,map_add,map_zero,scaled B x xr,divided C x xr,
    scaled E y yr,divided H y yr] using transformed

end Erdos132.DiamondSemilinear
#print axioms Erdos132.DiamondSemilinear.lift
#print axioms Erdos132.DiamondSemilinear.powered
