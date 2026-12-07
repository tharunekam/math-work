import TraceGalois
import Mathlib

namespace Erdos132.TraceGalois
open Finset Polynomial
open scoped Classical

/-- Recover the three coefficients of c+u·x+v/x from three nonzero
distinct arguments and values in a subfield. -/
theorem three_coefficients {L : Type*} [Field L] (F : Subfield L) (X Y : Fin 3→L)
    (xF : ∀i,X i∈F) (yF : ∀i,Y i∈F) (nz : ∀i,X i≠0) (distinct : Function.Injective X)
    (c u v : L) (row : ∀i,Y i=c+u*X i+v/X i) : c∈F ∧ u∈F ∧ v∈F := by
  let slope (i j : Fin 3) := (X i*Y i-X j*Y j)/(X i-X j)
  have sin (i j : Fin 3) : slope i j∈F := F.div_mem
    (F.sub_mem (F.mul_mem (xF i) (yF i)) (F.mul_mem (xF j) (yF j))) (F.sub_mem (xF i) (xF j))
  have expression (i j : Fin 3) (ij : i≠j) : slope i j=u*(X i+X j)+c := by
    apply (div_eq_iff (sub_ne_zero.mpr (fun eq => ij (distinct eq)))).mpr
    rw [row i,row j]
    field_simp [nz i,nz j]
    ring
  have C₁ := expression 0 1 (by decide)
  have C₂ := expression 0 2 (by decide)
  have ueq : (slope 0 1-slope 0 2)/(X 1-X 2)=u := by
    apply (div_eq_iff (sub_ne_zero.mpr (fun eq => (by decide : (1 : Fin 3)≠2) (distinct eq)))).mpr
    rw [C₁,C₂]
    ring
  have uF : u∈F := ueq ▸ F.div_mem (F.sub_mem (sin 0 1) (sin 0 2)) (F.sub_mem (xF 1) (xF 2))
  have ceq : slope 0 1-u*(X 0+X 1)=c := by rw [C₁];ring
  have cF : c∈F := ceq ▸ F.sub_mem (sin 0 1) (F.mul_mem uF (F.add_mem (xF 0) (xF 1)))
  have veq : (Y 0-c-u*X 0)*X 0=v := by
    rw [row 0]
    field_simp [nz 0]
    ring
  exact ⟨cF,uF,veq ▸ F.mul_mem (F.sub_mem (F.sub_mem (yF 0) cF) (F.mul_mem uF (xF 0))) (xF 0)⟩

/-- Four-site, coefficient-field version of the old-chord bound. The
quartic is proved nonzero through its cubic coefficient 2 c u. -/
theorem quartic_sites_general {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
    (σ : K≃ₐ[ℚ]K) (action : ∀x : K,x^m=1 → σ x=x^2)
    (c u v : K) (essential : c*u≠0 ∨ (c=0 ∧ u*v≠1)) (S : Finset K)
    (hits : ∀x∈S,x^m=1 ∧ ∃y : K,y^m=1 ∧ tr y=c+u*x+v/x) : S.card≤4 := by
  classical
  let P : K[X] := monomial 4 (u^2-σ u)+monomial 3 (2*c*u)+
    monomial 2 (c^2+2*u*v-2-σ c)+monomial 1 (2*c*v)+monomial 0 (v^2-σ v)
  have cubic : P.coeff 3=2*c*u := by
    simp only [P,coeff_add,coeff_monomial]
    norm_num
  have nonzero : P≠0 := by
    intro zero
    rcases essential with first|⟨zc,second⟩
    · rw [zero,coeff_zero] at cubic
      have h : (2 : K)*(c*u)=0 := by rw [←mul_assoc];exact cubic.symm
      exact first ((mul_eq_zero.mp h).resolve_left (by norm_num))
    · have middle : P.coeff 2=c^2+2*u*v-2-σ c := by
        simp only [P,coeff_add,coeff_monomial]
        norm_num
      rw [zero,coeff_zero,zc,map_zero] at middle
      apply second
      linear_combination -(1/2 : K)*middle
  have degree : P.natDegree≤4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro d hd
    have h₀ : d≠0 := by omega
    have h₁ : d≠1 := by omega
    have h₂ : d≠2 := by omega
    have h₃ : d≠3 := by omega
    have h₄ : d≠4 := by omega
    simp only [P,coeff_add,coeff_monomial,if_neg (Ne.symm h₀),if_neg (Ne.symm h₁),
      if_neg (Ne.symm h₂),if_neg (Ne.symm h₃),if_neg (Ne.symm h₄),zero_add]
  have vanishes (x : K) (hx : x∈S) : eval x P=0 := by
    obtain ⟨xr,y,yr,eq⟩ := hits x hx
    have nx : x≠0 := by
      intro zero
      rw [zero,zero_pow (NeZero.ne m)] at xr
      exact zero_ne_one xr
    have relation : (c+u*x+v/x)^2-2=σ c+σ u*x^2+σ v/x^2 := calc
      _=(tr y)^2-2 := by rw [eq]
      _=σ (tr y) := (trace_doubles σ action y yr).symm
      _=_ := by rw [eq,map_add,map_add,map_mul,map_div₀,action x xr]
    calc
      eval x P=x^2*((c+u*x+v/x)^2-2-(σ c+σ u*x^2+σ v/x^2)) := by
        simp only [P,eval_add,eval_monomial]
        field_simp [nx]
        <;> ring
      _=0 := by rw [relation,sub_self,mul_zero]
  by_contra! large
  exact nonzero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S vanishes (by omega))

/-- Nonzero translations are covered by the cubic coefficient alone. -/
theorem quartic_sites {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
    (σ : K≃ₐ[ℚ]K) (action : ∀x : K,x^m=1 → σ x=x^2) (c u v : K)
    (cn : c≠0) (un : u≠0) (S : Finset K)
    (hits : ∀x∈S,x^m=1 ∧ ∃y : K,y^m=1 ∧ tr y=c+u*x+v/x) : S.card≤4 :=
  quartic_sites_general σ action c u v (Or.inl (mul_ne_zero cn un)) S hits

end Erdos132.TraceGalois
#print axioms Erdos132.TraceGalois.three_coefficients
#print axioms Erdos132.TraceGalois.quartic_sites
#print axioms Erdos132.TraceGalois.quartic_sites_general
