import DiamondEight
import TraceQuartic
import OddChordProducts

namespace Erdos132.PowerCircle

open Finset Polynomial TraceGalois
open scoped Polynomial ComplexConjugate Classical

/-- Power substitutions are needed only at the finitely many marked sites.
Their observer coefficients can be arbitrary complex numbers. -/
theorem eight (σ : ℂ→+*ℂ) (S : Finset (ℂ×ℂ)) (p v : ℂ) (pn : p≠0) (vn : v≠0)
    (different : ‖p‖≠‖v‖) (unit : ∀e∈S,‖e.1‖=1 ∧ ‖e.2‖=1)
    (act : ∀e∈S,σ e.1=e.1^2 ∧ σ e.2=e.2^2) :
    (S.filter (fun e => dist p e.1=dist v e.2)).card≤8 := by
  classical
  apply DiamondPhysical.ordered_bound S p v pn vn different unit 8
  intro a b c f h an bn cn fn hn
  apply DiamondElimination.eight _ a b c f h (σ a) (σ b) (σ c) (σ f) (σ h) an bn cn fn hn
    (fun e => fn (σ.injective (e.trans σ.map_zero.symm)))
  · intro e he
    obtain ⟨l,r⟩ := unit e (Finset.mem_filter.mp he).1
    exact ⟨PhysicalOddSpokes.nonzero_of_unit l,PhysicalOddSpokes.nonzero_of_unit r⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e he
    obtain ⟨hs,old⟩ := Finset.mem_filter.mp he
    obtain ⟨x,y⟩ := act e hs
    have hσ := congrArg (fun z => σ z) old
    simpa only [DiamondPhysical.diamond,map_add,map_mul,map_div₀,map_zero,x,y] using hσ

theorem trace_action {K : Type*} [Field K] (σ : K→+*K) {x : K} (xn : x≠0) (act : σ x=x^2) :
    σ (tr x)=(tr x)^2-2 := by
  simp only [tr,map_add,map_inv₀,act]
  field_simp [xn] <;> ring

theorem quartic {K : Type*} [Field K] [CharZero K] (σ : K→+*K)
    (c u v : K) (essential : c*u≠0 ∨ (c=0 ∧ u*v≠1)) (S : Finset K)
    (hits : ∀x∈S,x≠0 ∧ σ x=x^2 ∧ ∃y : K,y≠0 ∧ σ y=y^2 ∧ tr y=c+u*x+v/x) : S.card≤4 := by
  classical
  let P : K[X] := monomial 4 (u^2-σ u)+monomial 3 (2*c*u)+
    monomial 2 (c^2+2*u*v-2-σ c)+monomial 1 (2*c*v)+monomial 0 (v^2-σ v)
  have cubic : P.coeff 3=2*c*u := by
    simp [P,coeff_monomial]
  have nonzero : P≠0 := by
    intro zero
    rcases essential with first|⟨zc,second⟩
    · rw [zero,coeff_zero] at cubic
      have h : (2 : K)*(c*u)=0 := by rw [←mul_assoc];exact cubic.symm
      exact first ((mul_eq_zero.mp h).resolve_left (by norm_num))
    · have middle : P.coeff 2=c^2+2*u*v-2-σ c := by simp [P,coeff_monomial]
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
    simp [P,coeff_monomial,h₀,h₁,h₂,h₃,h₄,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄]
  have vanishes (x : K) (hx : x∈S) : eval x P=0 := by
    obtain ⟨nx,xr,y,ny,yr,eq⟩ := hits x hx
    have relation : (c+u*x+v/x)^2-2=σ c+σ u*x^2+σ v/x^2 := calc
      _=(tr y)^2-2 := by rw [eq]
      _=σ (tr y) := (trace_action σ ny yr).symm
      _=_ := by rw [eq,map_add,map_add,map_mul,map_div₀,xr]
    calc
      eval x P=x^2*((c+u*x+v/x)^2-2-(σ c+σ u*x^2+σ v/x^2)) := by
        simp only [P,eval_add,eval_monomial]
        field_simp [nx]
        <;> ring
      _=0 := by rw [relation,sub_self,mul_zero]
  by_contra! large
  exact nonzero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S vanishes (by omega))

private theorem norm_product (p : ℂ) : p*conj p=((‖p‖^2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem two_ring_trace {p q x y : ℂ} (xu : ‖x‖=1) (yu : ‖y‖=1)
    (matchSpoke : dist p (q*x)=dist 1 y) :
    tr y=(2-((‖p‖^2 : ℝ) : ℂ)-((‖q‖^2 : ℝ) : ℂ))+(conj p*q)*x+(p*conj q)/x := by
  have nz : x≠0 := by
    rintro rfl
    exact zero_ne_one ((norm_zero : ‖(0 : ℂ)‖=0).symm.trans xu)
  have inverse : conj x=x⁻¹ := by rw [Complex.inv_def,Complex.normSq_eq_norm_sq,xu];norm_num
  have lhs : (((dist p (q*x))^2 : ℝ) : ℂ)=
      ((‖p‖^2 : ℝ) : ℂ)+((‖q‖^2 : ℝ) : ℂ)-(conj p*q)*x-(p*conj q)/x := by
    calc
      _=(p-q*x)*conj (p-q*x) := by rw [dist_eq_norm,Complex.sq_norm,Complex.mul_conj]
      _=p*conj p+q*conj q*(x*x⁻¹)-(conj p*q)*x-(p*conj q)*x⁻¹ := by
        rw [map_sub,map_mul,inverse]
        ring
      _=_ := by rw [mul_inv_cancel₀ nz,mul_one,norm_product p,norm_product q,div_eq_mul_inv]
  have rhs := Erdos132.DiamondPhysical.square 1 y yu
  simp only [map_one,mul_one,one_mul,one_div] at rhs
  have same := congrArg (fun d : ℝ => ((d^2 : ℝ) : ℂ)) matchSpoke
  change (((dist p (q*x))^2 : ℝ) : ℂ)=(((dist 1 y)^2 : ℝ) : ℂ) at same
  rw [lhs,rhs] at same
  unfold tr
  linear_combination same

theorem physical_four (σ : ℂ→+*ℂ) (p q : ℂ) (pn : p≠0) (qn : q≠0)
    (nonunit : ‖p‖≠1 ∨ ‖q‖≠1) (S : Finset ℂ)
    (hits : ∀x∈S,‖x‖=1 ∧ σ x=x^2 ∧ ∃y : ℂ,‖y‖=1 ∧ σ y=y^2 ∧ dist p (q*x)=dist 1 y) :
    S.card≤4 := by
  let r : ℝ := ‖p‖^2
  let s : ℝ := ‖q‖^2
  let c : ℂ := 2-(r:ℂ)-(s:ℂ)
  let u : ℂ := conj p*q
  let v : ℂ := p*conj q
  have uv : u*v=((r*s : ℝ) : ℂ) := by
    change (conj p*q)*(p*conj q)=((r*s : ℝ) : ℂ)
    calc
      _=(p*conj p)*(q*conj q) := by ring
      _=_ := by rw [norm_product,norm_product,Complex.ofReal_mul]
  have un : u≠0 := mul_ne_zero (fun eq => pn ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))) qn
  have essential : c*u≠0 ∨ (c=0 ∧ u*v≠1) := by
    by_cases cn : c=0
    · right
      refine ⟨cn,?_⟩
      intro product
      have sum : 2-r-s=0 := by
        change (2 : ℂ)-(r : ℂ)-(s : ℂ)=0 at cn
        exact_mod_cast cn
      have prod : r*s=1 := Complex.ofReal_injective (uv.symm.trans product)
      have square : (r-1)^2=0 := by nlinarith only [prod,congrArg (fun t : ℝ => r*t) sum]
      have ro : r=1 := by
        rw [pow_two] at square
        exact sub_eq_zero.mp ((mul_eq_zero.mp square).elim id id)
      have so : s=1 := by linarith
      change ‖p‖^2=1 at ro
      change ‖q‖^2=1 at so
      rcases nonunit with a|b
      · exact a (by nlinarith only [ro,norm_nonneg p])
      · exact b (by nlinarith only [so,norm_nonneg q])
    · exact Or.inl (mul_ne_zero cn un)
  apply quartic σ c u v essential S
  intro x hx
  obtain ⟨xu,xa,y,yu,ya,hit⟩ := hits x hx
  exact ⟨PhysicalOddSpokes.nonzero_of_unit xu,xa,y,PhysicalOddSpokes.nonzero_of_unit yu,ya,two_ring_trace xu yu hit⟩

#print axioms eight
#print axioms trace_action
#print axioms quartic
#print axioms physical_four

end Erdos132.PowerCircle
