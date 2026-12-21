import VaughanFiniteBankEscape

/-! No finite list of natural-polynomial first denominators and divisor pairs
can supply a weighted-branch witness on every prime in a progression 1+Pk.
This module also treats zero constant terms of the first denominator. -/

namespace SierpinskiFiniteBank

/-- A natural polynomial is affine, or dominates the square at every
positive input. This form uses neither degree conventions nor limits. -/
theorem affine_or_quadratic (g : Polynomial ℕ) :
    (∃ B C : ℕ, ∀ k : ℕ, g.eval k=B+C*k) ∨
    (∀ k : ℕ, 0<k → k*k≤g.eval k) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨B,C,ep⟩|qp
    · rcases hq with ⟨D,E,eqn⟩|qq
      · exact Or.inl ⟨B+D,C+E,fun k => by rw [Polynomial.eval_add,ep,eqn]; ring⟩
      · exact Or.inr (fun k hk => by rw [Polynomial.eval_add]; have z:=qq k hk; omega)
    · exact Or.inr (fun k hk => by rw [Polynomial.eval_add]; have z:=qp k hk; omega)
  | monomial i a =>
    by_cases az : a=0
    · exact Or.inl ⟨0,0,fun k => by simp [Polynomial.eval_monomial,az]⟩
    cases i with
    | zero => exact Or.inl ⟨a,0,fun k => by simp [Polynomial.eval_monomial]⟩
    | succ i =>
      cases i with
      | zero => exact Or.inl ⟨0,a,fun k => by simp [Polynomial.eval_monomial]⟩
      | succ i =>
        apply Or.inr
        intro k hk
        have large : 1≤a*k^i := Nat.mul_pos (by omega) (pow_pos hk _)
        calc
          k*k=1*(k*k) := by simp
          _ ≤ (a*k^i)*(k*k) := Nat.mul_le_mul_right _ large
          _ = (Polynomial.monomial (i+1+1) a).eval k := by
            rw [Polynomial.eval_monomial,pow_succ,pow_succ]; ring

/-- Clear denominators after formally evaluating at the positive reciprocal
of s. The constant is positive whenever the original value is positive. -/
theorem reciprocal_constant (H : Polynomial ℕ) {s : ℕ} (hs : 0<s) :
    ∃ e M : ℕ, (∀ k : ℕ, 0<H.eval k → 0<M) ∧
      ∀ k : ℕ, 0<k → s^e*H.eval k ≡ M [MOD s*k-1] := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,U,pU,modU⟩ := hp
    obtain ⟨e,V,pV,modV⟩ := hq
    refine ⟨d+e,s^e*U+s^d*V,?_,?_⟩
    · intro k good
      rw [Polynomial.eval_add] at good
      by_cases pos : 0<p.eval k
      · have pp := Nat.mul_pos (pow_pos hs e) (pU k pos)
        omega
      · have qq := Nat.mul_pos (pow_pos hs d) (pV k (by omega))
        omega
    · intro k hk
      have h := ((modU k hk).mul_left (s^e)).add ((modV k hk).mul_left (s^d))
      calc
        s^(d+e)*(p+q).eval k =
          s^e*(s^d*p.eval k)+s^d*(s^e*q.eval k) := by rw [pow_add,Polynomial.eval_add]; ring
        _ ≡ _ [MOD s*k-1] := h
  | monomial i a =>
    refine ⟨i,a,?_,?_⟩
    · intro k pos
      by_contra! zero
      have az : a=0 := by omega
      simp [Polynomial.eval_monomial,az] at pos
    · intro k hk
      have sk : 0<s*k := Nat.mul_pos hs hk
      have one : 1 ≡ s*k [MOD s*k-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
      calc
        s^i*(Polynomial.monomial i a).eval k = a*(s*k)^i := by
          rw [Polynomial.eval_monomial,mul_pow]; ring
        _ ≡ a*1^i [MOD s*k-1] := (one.symm.pow i).mul_left a
        _ = a := by simp

theorem moving_offset_eventually_fails (H : Polynomial ℕ) {s : ℕ} (hs : 0<s) :
    ∃ K : ℕ, ∀ k : ℕ, K<k → 0<H.eval k → ¬(s*k-1∣H.eval k) := by
  obtain ⟨e,M,pos,cong⟩ := reciprocal_constant H hs
  refine ⟨M+1,?_⟩
  intro k large hp divides
  have hkm : k ≤ s*k := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k hs
  have scaled : s*k-1∣s^e*H.eval k := dvd_mul_of_dvd_right divides _
  have cm : s*k-1∣M := Nat.modEq_zero_iff_dvd.mp
    ((cong k (by omega)).symm.trans (Nat.modEq_zero_iff_dvd.mpr scaled))
  have bound := Nat.le_of_dvd (pos k hp) cm
  omega

structure Trial where
  x : Polynomial ℕ
  a : Polynomial ℕ
  b : Polynomial ℕ

def admissible (R : Trial) (n k : ℕ) : Prop :=
  n<5*R.x.eval k ∧ 5*R.x.eval k≤3*n ∧
  R.a.eval k∣R.x.eval k ∧ R.b.eval k∣R.x.eval k ∧
  (5*R.x.eval k-n∣R.a.eval k+R.b.eval k ∨
   5*R.x.eval k-n∣R.a.eval k+n*R.b.eval k)

theorem zero_constant_eventually_fails (R : Trial) (zero : R.x.eval 0=0) (P : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K<k → ¬admissible R (1+P*k) k := by
  rcases affine_or_quadratic R.x with ⟨B,C,ex⟩|quad
  · have bz : B=0 := by have at0:=ex 0; simp only [Nat.mul_zero,Nat.add_zero] at at0; omega
    have lin (k : ℕ) : R.x.eval k=C*k := by simpa only [bz,Nat.zero_add] using ex k
    by_cases coef : 5*C≤P
    · refine ⟨0,?_⟩
      rintro k _k ⟨lo,_,_,_,_⟩
      rw [lin] at lo
      have u : (5*C)*k≤P*k := Nat.mul_le_mul_right k coef
      rw [Nat.mul_assoc] at u
      omega
    · let s := 5*C-P
      have hs : 0<s := by dsimp [s]; omega
      let H₁ := R.a+R.b
      let H₂ := R.a+(1+Polynomial.C P*Polynomial.X)*R.b
      obtain ⟨K₁,t₁⟩ := moving_offset_eventually_fails H₁ hs
      obtain ⟨K₂,t₂⟩ := moving_offset_eventually_fails H₂ hs
      refine ⟨max K₁ K₂,?_⟩
      rintro k large ⟨low,_,ad,_,hit⟩
      have hx : 0<R.x.eval k := by omega
      have ap := Nat.pos_of_dvd_of_pos ad hx
      have xoff : 5*R.x.eval k-(1+P*k)=s*k-1 := by
        have sm : s*k=(5*C)*k-P*k := Nat.sub_mul _ _ _
        rw [Nat.mul_assoc] at sm
        rw [lin]
        omega
      have e₁ : H₁.eval k=R.a.eval k+R.b.eval k := by simp [H₁]
      have e₂ : H₂.eval k=R.a.eval k+(1+P*k)*R.b.eval k := by simp [H₂]
      rcases hit with first|second
      · exact t₁ k (lt_of_le_of_lt (le_max_left _ _) large) (by rw [e₁]; omega)
          (by simpa only [e₁,xoff] using first)
      · exact t₂ k (lt_of_le_of_lt (le_max_right _ _) large) (by rw [e₂]; omega)
          (by simpa only [e₂,xoff] using second)
  · refine ⟨3*P+3,?_⟩
    rintro k large ⟨_lo,hi,_,_,_⟩
    have q := quad k (by omega)
    have u := Nat.mul_le_mul_right k (show 3*P+3≤k by omega)
    have positive := Nat.zero_le (P*k)
    nlinarith only [q,hi,u,large,positive]

private theorem rule_eventually_fails (R : Trial) (P : ℕ) :
    ∃ m K : ℕ, 0 < m ∧ ∀ k : ℕ, K<k → m∣k → ¬admissible R (1+P*k) k := by
  by_cases zero : R.x.eval 0=0
  · obtain ⟨K,all⟩ := zero_constant_eventually_fails R zero P
    exact ⟨1,K,by decide,fun k h _ => all k h⟩
  · let T : PolynomialRule := ⟨R.x,R.a,R.b,by omega⟩
    refine ⟨ruleModulus T.toRule,0,ruleModulus_pos _,?_⟩
    rintro k _k div ⟨_,_,a,b,h⟩
    exact excludes_progression T.toRule div P ⟨a,b,h⟩

private theorem bank_eventually_fails (rs : List Trial) (P : ℕ) :
    ∃ m K : ℕ, 0 < m ∧ ∀ k : ℕ, K<k → m∣k →
      ∀ R∈rs, ¬admissible R (1+P*k) k := by
  induction rs with
  | nil => exact ⟨1,0,by decide,by simp⟩
  | cons R rs ih =>
    obtain ⟨m,K,hm,first⟩ := rule_eventually_fails R P
    obtain ⟨s,J,hs,more⟩ := ih
    refine ⟨m*s,max K J,Nat.mul_pos hm hs,?_⟩
    intro k large div T elem
    rcases List.mem_cons.mp elem with eqn|mem
    · subst T
      exact first k (lt_of_le_of_lt (le_max_left _ _) large) ((dvd_mul_right m s).trans div)
    · exact more k (lt_of_le_of_lt (le_max_right _ _) large) ((dvd_mul_left s m).trans div) T mem

theorem all_polynomial_trials_prime_escape (rs : List Trial) {P : ℕ} (hP : 0<P)
    (bound : ℕ) : ∃ p k : ℕ, p.Prime ∧ bound<p ∧ p=1+P*k ∧
    ∀ R∈rs, ¬admissible R p k := by
  obtain ⟨m,K,hm,all⟩ := bank_eventually_fails rs P
  obtain ⟨p,hp,gt,pc⟩ := Nat.exists_prime_gt_modEq_one (max bound (1+P*K)) (ne_of_gt (Nat.mul_pos hP hm))
  obtain ⟨t,et⟩ := pc.symm.dvd'
  have lower := hp.two_le
  have name : p=1+P*(m*t) := by
    have assoc := Nat.mul_assoc P m t
    omega
  have bound' := lt_of_le_of_lt (le_max_left _ _) gt
  have bigger := lt_of_le_of_lt (le_max_right _ _) gt
  have idx : K < m*t := by
    by_contra! le
    have bad:=Nat.mul_le_mul_left P le
    omega
  exact ⟨p,m*t,hp,bound',name,fun R hr => by rw [name]; exact all (m*t) idx (dvd_mul_right m t) R hr⟩

end SierpinskiFiniteBank
