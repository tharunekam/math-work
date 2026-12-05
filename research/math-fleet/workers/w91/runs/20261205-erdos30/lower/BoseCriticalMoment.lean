import BoseQuarticField

namespace W91.BoseCriticalMoment

open W91.BoseQuarticBridge W91.BoseQuarticField Polynomial

noncomputable section

variable {E : Type*} [Field E]

/-- The product vanishes at a nonzero phase exactly when one of the
consecutive exponents has trace one. -/
def windowPoly (x y : E) (q L : ℕ) : Polynomial E :=
  ∏ i ∈ Finset.range L, (1-C (x^i)*X-C (y^i)*X^q)

theorem windowPoly_eval (x y z : E) (q L : ℕ) :
    (windowPoly x y q L).eval z =
    ∏ i ∈ Finset.range L, (1-x^i*z-y^i*z^q) := by
  simp [windowPoly,Polynomial.eval_prod]

theorem windowPoly_degree (x y : E) (q L : ℕ) (hq : 0 < q) :
    (windowPoly x y q L).natDegree≤L*q := by
  induction L with
  | zero => simp [windowPoly]
  | succ L ih =>
    have hfactor : (1-C (x^L)*X-C (y^L)*X^q).natDegree≤q := by
      compute_degree <;> omega
    have he : windowPoly x y q (L+1) =
        windowPoly x y q L*(1-C (x^L)*X-C (y^L)*X^q) := by
      simp only [windowPoly,Finset.prod_range_succ]
    rw [he,Nat.succ_mul]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih hfactor)

private theorem two_multiples (M i : ℕ) (hM : 0 < M) (hi : i < 2*M) :
    M∣i ↔ i=0 ∨ i=M := by
  constructor
  · rintro ⟨k,rfl⟩
    by_cases hz : k=0
    · simp [hz]
    by_cases ho : k=1
    · simp [ho]
    have hk : 2≤k := by omega
    have hb := Nat.mul_le_mul_left M hk
    rw [Nat.mul_comm M 2] at hb
    omega
  · rintro (rfl | rfl) <;> simp

/-- Below twice the order of the unit group, the constant and middle
coefficient alone give the unit-group evaluation sum. -/
theorem unit_moment [Fintype E] (P : Polynomial E) (M : ℕ) (hM : 0 < M)
    (hcard : Fintype.card E-1=M) (hdeg : P.natDegree < 2*M) :
    ∑ z : Eˣ, P.eval (z:E) = -P.coeff 0-P.coeff M := by
  classical
  have hcoeff (i : ℕ) (hi : i∈Finset.range (2*M)) :
      P.coeff i * (∑ z : Eˣ, (z:E)^i) =
      (if i=0 then -P.coeff 0 else 0) + (if i=M then -P.coeff M else 0) := by
    rw [FiniteField.sum_pow_units,hcard,two_multiples M i hM (Finset.mem_range.mp hi)]
    by_cases h0 : i=0
    · subst i
      simp [Nat.ne_of_gt hM,Ne.symm (Nat.ne_of_gt hM)]
    by_cases hm : i=M
    · subst i
      simp [h0]
    · simp [h0,hm]
  calc
    ∑ z : Eˣ, P.eval (z:E) =
      ∑ z : Eˣ, ∑ i ∈ Finset.range (2*M), P.coeff i*(z:E)^i := by
        apply Finset.sum_congr rfl
        intro z _
        exact Polynomial.eval_eq_sum_range' hdeg _
    _ = ∑ i ∈ Finset.range (2*M), P.coeff i*(∑ z : Eˣ, (z:E)^i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (2*M),
        ((if i=0 then -P.coeff 0 else 0)+(if i=M then -P.coeff M else 0)) :=
      Finset.sum_congr rfl hcoeff
    _ = -P.coeff 0-P.coeff M := by
      have ha : 0 < 2*M := by omega
      have hb : M < 2*M := by omega
      simp [Finset.sum_add_distrib,ha,hb,sub_eq_add_neg]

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
  have ht : phase e t=(z:E) := by simp only [phase,t,e.apply_symm_apply]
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
