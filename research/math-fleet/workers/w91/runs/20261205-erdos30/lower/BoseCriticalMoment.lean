import BoseQuarticField
import BoseWindowPolynomial

namespace W91.BoseCriticalMoment

open W91.BoseQuarticBridge W91.BoseQuarticField Polynomial

noncomputable section

variable {E : Type*} [Field E]

/-- A single coefficient test produces an actual start phase in the
cyclic quadratic-field trace ruler, at the critical length 2q−1. -/
theorem critical_coefficient_empty_arc {M : ℕ} [NeZero M]
    (F : Type*) [Field F] [Fintype F] [Fintype E] [Algebra F E]
    (hsize : Fintype.card E=(Fintype.card F)^2) (e : ZMod M ≃+ Additive Eˣ)
    (q : ℕ) (hq : 2 < q) (hcard : Fintype.card F=q) (hM : M=q^2-1)
    (x : E) (hx : x=phase e 1)
    (hcoeff : (windowPoly x (x^q) q (2*q-1)).coeff M ≠ -1) :
    ∃ t : ZMod M, ∀ i : ℕ, i < 2*q-1 → t+(i : ZMod M)∉ruler e (conjugation F E hsize) := by
  classical
  let P := windowPoly x (x^q) q (2*q-1)
  have hne : q≠0 := by omega
  have hzero : P.coeff 0=1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [P,windowPoly_eval,hne]
  have hq2 : 0 < q^2 := by positivity
  have hMpos := NeZero.pos M
  have hs : Fintype.card E-1=M := by rw [hsize,hcard,hM]
  have hd : P.natDegree < 2*M := by
    apply (windowPoly_degree x (x^q) q (2*q-1) (by omega)).trans_lt
    have hr : 2*q-1+1=2*q := by omega
    have hr' := congrArg (fun n : ℕ => n*q) hr
    have hh : (2*q-1)*q+q=2*q^2 := by
      simpa only [Nat.add_mul,one_mul,Nat.mul_assoc,pow_two] using hr'
    omega
  have hsum : (∑ z : Eˣ, P.eval (z:E))≠0 := by
    rw [unit_moment P M hMpos hs hd,hzero]
    intro he
    apply hcoeff
    linear_combination -he
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  let t := e.symm (Additive.ofMul z)
  have ht : phase e t=(z:E) := by
    simp only [phase,t,e.apply_symm_apply]
    rfl
  refine ⟨t,?_⟩
  intro i hi hm
  have hm' := (mem_shift e (conjugation F E hsize) t i).mp hm
  rw [ht,← hx,conjugation_apply,hcard,mul_pow] at hm'
  have hy : (x^q)^i=(x^i)^q := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have hf : 1-x^i*(z:E)-(x^q)^i*(z:E)^q=0 := by
    rw [hy]
    linear_combination -hm'
  apply hz
  rw [show P=windowPoly x (x^q) q (2*q-1) from rfl,windowPoly_eval]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) hf

end

end W91.BoseCriticalMoment
