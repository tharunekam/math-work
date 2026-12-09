import FiveFreyIntegralCharts
import FiveTranslationFibre
import Mathlib.FieldTheory.IsAlgClosed.Basic

open scoped BigOperators
namespace BealCM.FiveFibre

/-- Simultaneous actual Frey roots, with their normalized integral differences
and five distinct residue parameters in cyclotomic coordinates. -/
theorem simultaneous_frey_roots {R k : Type*} [CommRing R] [IsDomain R] [Field k] [CharP k 5]
    [IsAdicComplete (Ideal.span ({5} : Set R)) R]
    (red : R→+*k) (z b a u : R) (ha : IsUnit a) (hb : b^5=a)
    (hz : z^4+z^3+z^2+z+1=0) (hz₀ : red z=1) (hz₁ : z≠1) :
    ∃ r D : Fin 5→R, Function.Injective r ∧
      (∀ j, r j^6+50*u*r j^3-a*r j+125*u^2=0) ∧
      (∀ j, (5:R)∣r j-b*z^j.val) ∧ (∀ j, (z-1)*D j=r j-r 0) ∧
      (∀ j, red (D j)=red b*(j.val:k)) := by
  have hz₅ : z^5=1 := by linear_combination (z-1)*hz
  have hr (j : Fin 5) := BealCM.frey_root_near_kummer u a (b*z^j.val)
    (by rw [mul_pow,←pow_mul,Nat.mul_comm, pow_mul,hz₅,one_pow,mul_one,hb]) ha
  choose r hd hF _ using hr
  choose e he using hd
  obtain ⟨D,hD,hm⟩ := matched_five_residues red z b e hz hz₀
  have expand (j : Fin 5) : b*z^j.val+5*e j=r j := by linear_combination -(he j)
  simp_rw [expand] at hD
  have hb₀ : red b≠0 := by
    intro hb₀
    have hzero : red a=0 := by rw [←hb,map_pow,hb₀]; norm_num
    exact (ha.map red).ne_zero hzero
  have hm' (j : Fin 5) : ((j.val:k))=ZMod.castHom (by decide : 5∣5) k (show ZMod 5 from j) := by
    fin_cases j <;> norm_num
  refine ⟨r,D,?_,hF,fun j => ⟨e j,he j⟩,hD,hm⟩
  intro i j hij
  have dh : D i=D j := mul_left_cancel₀ (sub_ne_zero.mpr hz₁) (by rw [hD,hD,hij])
  have eq := congrArg red dh
  rw [hm,hm] at eq
  have same := mul_left_cancel₀ hb₀ eq
  rw [hm',hm'] at same
  exact (ZMod.castHom (by decide : 5∣5) k).injective same

/-- After z=b x, the affine branch polynomial in the geometric fibre becomes
b^5(x^5-x).  The multiplier at the separated sixth branch has residue one. -/
theorem residue_branch_polynomial {R k : Type*} [CommRing R] [Field k] [CharP k 5]
    (red : R→+*k) (b γ : R) (D : Fin 5→R) (hγ : red γ=0)
    (hD : ∀ j, red (D j)=red b*(j.val:k)) (x : k) :
    (1+red γ*(red b*x))*(∏ j : Fin 5, red b*x-red (D j))=(red b)^5*(x^5-x) := by
  let m : ZMod 5→+*k := ZMod.castHom (by decide : 5∣5) k
  have hm (j : Fin 5) : (j.val:k)=m (show ZMod 5 from j) := by fin_cases j <;> norm_num [m]
  have eq (j : Fin 5) : red b*x-red (D j)=red b*(x-m (show ZMod 5 from j)) := by
    rw [hD,hm]; ring
  simp only [hγ,zero_mul,add_zero,one_mul]
  simp_rw [eq]
  rw [Finset.prod_mul_distrib]
  change (∏ _j : Fin 5, red b)*(∏ j : ZMod 5,x-m j)=_
  rw [orbit_factor]
  simp

/-- The mixed-characteristic model has geometric affine equation y²=x⁵−x.
The square-root scaling is obtained over the algebraically closed residue field. -/
theorem geometric_frey_affine {R k : Type*} [CommRing R] [Field k] [CharP k 5] [IsAlgClosed k]
    (red : R→+*k) (b γ : R) (D : Fin 5→R) (hb : red b≠0)
    (hγ : red γ=0) (hD : ∀ j, red (D j)=red b*(j.val:k)) :
    ∃ s : k, s≠0 ∧ ∀ x v : k,
      ((s*v)^2=(1+red γ*(red b*x))*(∏ j : Fin 5,red b*x-red (D j))) ↔ v^2=x^5-x := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq ((red b)^5) (by decide : 0<2)
  have bs : (red b)^5≠0 := pow_ne_zero _ hb
  refine ⟨s,fun hz => bs (by rw [←hs,hz]; norm_num),?_⟩
  intro x v
  rw [residue_branch_polynomial red b γ D hγ hD,mul_pow,hs]
  exact mul_right_inj' bs

/-- With d_j in the five-element residue orbit, the infinity chart at
t=0 has exactly the one point s=0; its branch-polynomial linear term is one. -/
theorem smooth_reduced_infinity {k : Type*} [Field k] (D : Fin 5→k) :
    let G : Polynomial k := Polynomial.X * ∏ j:Fin 5, (1-Polynomial.C (D j)*Polynomial.X)
    Polynomial.eval 0 G=0 ∧ Polynomial.eval 0 G.derivative=1 ∧
      ∀ s : k, s^2=Polynomial.eval 0 G ↔ s=0 := by
  dsimp only
  simp [Polynomial.derivative_mul,Polynomial.eval_prod]

#print axioms simultaneous_frey_roots
#print axioms geometric_frey_affine
#print axioms smooth_reduced_infinity
end BealCM.FiveFibre
