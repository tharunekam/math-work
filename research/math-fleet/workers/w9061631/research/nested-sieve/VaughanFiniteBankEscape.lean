import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic

/-! A finite bank of congruence-preserving trial triples cannot settle the
weighted problem on primes in an arbitrary progression starting at one.
The first denominator must have positive constant term. No validity is
assumed for the divisors outside the inputs where a trial claims success. -/

namespace SierpinskiFiniteBank

def PreservesZero (g : ℕ → ℕ) : Prop := ∀ k : ℕ, g k ≡ g 0 [MOD k]

structure Rule where
  x : ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  x0 : 0<x 0
  stableX : PreservesZero x
  stableA : PreservesZero a
  stableB : PreservesZero b

def succeeds (R : Rule) (n k : ℕ) : Prop :=
  R.a k∣R.x k ∧ R.b k∣R.x k ∧
    (5*R.x k-n∣R.a k+R.b k ∨ 5*R.x k-n∣R.a k+n*R.b k)

def tag (x0 u0 : ℕ) : ℕ := if u0=0 then x0+1 else u0

private theorem positive_tag (x u : ℕ) : 0<tag x u := by
  unfold tag
  split <;> omega

/-- Testing on one suitable subprogression forces every successful divisor
to have a positive constant which divides the constant first denominator. -/
theorem specialize_divisor {X U : ℕ → ℕ} (sx : PreservesZero X) (su : PreservesZero U)
    (hx : 0<X 0) {k : ℕ} (period : tag (X 0) (U 0) ∣ k) (hit : U k∣X k) :
    0<U 0 ∧ U 0∣X 0 := by
  let m := tag (X 0) (U 0)
  have zero : U 0 ≡ 0 [MOD m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    by_cases e : U 0=0
    · simp [e]
    · simpa only [m,tag,if_neg e] using (dvd_refl (U 0))
  have uk : m∣U k := Nat.modEq_zero_iff_dvd.mp (((su k).of_dvd period).trans zero)
  have xk : m∣X k := uk.trans hit
  have x0 : m∣X 0 := Nat.modEq_zero_iff_dvd.mp
    (((sx k).of_dvd period).symm.trans (Nat.modEq_zero_iff_dvd.mpr xk))
  by_cases e : U 0=0
  · have bad := Nat.le_of_dvd hx x0
    have absurdity : X 0 + 1 ≤ X 0 := by simpa [m,tag,e] using bad
    omega
  · exact ⟨by omega,by simpa only [m,tag,if_neg e] using x0⟩

def ruleModulus (R : Rule) : ℕ :=
  (5*R.x 0-1)*tag (R.x 0) (R.a 0)*tag (R.x 0) (R.b 0)

theorem ruleModulus_pos (R : Rule) : 0<ruleModulus R := by
  have h := R.x0
  exact Nat.mul_pos (Nat.mul_pos (by omega) (positive_tag _ _)) (positive_tag _ _)

theorem excludes_progression (R : Rule) {k : ℕ} (multiple : ruleModulus R∣k) (P : ℕ) :
    ¬succeeds R (1+P*k) k := by
  let f := 5*R.x 0-1
  let A := tag (R.x 0) (R.a 0)
  let B := tag (R.x 0) (R.b 0)
  have fm : f∣k := (show f∣ruleModulus R from ⟨A*B,by dsimp [ruleModulus,f,A,B]; ring⟩).trans multiple
  have am : A∣k := (show A∣ruleModulus R from ⟨f*B,by dsimp [ruleModulus,f,A,B]; ring⟩).trans multiple
  have bm : B∣k := (show B∣ruleModulus R from ⟨f*A,by dsimp [ruleModulus,f,A,B]; ring⟩).trans multiple
  rintro ⟨ad,bd,hit⟩
  obtain ⟨ap,da⟩ := specialize_divisor R.stableX R.stableA R.x0 am ad
  obtain ⟨bp,db⟩ := specialize_divisor R.stableX R.stableB R.x0 bm bd
  have X := R.x0
  have au := Nat.le_of_dvd X da
  have bu := Nat.le_of_dvd X db
  have sf : ¬f∣R.a 0+R.b 0 := by
    intro d
    have le := Nat.le_of_dvd (by omega : 0<R.a 0+R.b 0) d
    dsimp [f] at le
    omega
  have k0 := Nat.modEq_zero_iff_dvd.mpr fm
  have pn : 1+P*k ≡ 1 [MOD f] := by
    simpa only [Nat.mul_zero,Nat.add_zero] using ((k0.mul_left P).add_left 1)
  have x1 : 1 ≡ 5*R.x 0 [MOD f] :=
    (Nat.modEq_iff_dvd' (by omega : 1≤5*R.x 0)).mpr (dvd_refl f)
  have off : f∣5*R.x k-(1+P*k) :=
    (pn.trans (x1.trans (((R.stableX k).of_dvd fm).mul_left 5).symm)).dvd'
  have ac := (R.stableA k).of_dvd fm
  have bc := (R.stableB k).of_dvd fm
  apply sf
  rcases hit with h|h
  · exact Nat.modEq_zero_iff_dvd.mp ((ac.add bc).symm.trans (Nat.modEq_zero_iff_dvd.mpr (off.trans h)))
  · have weighted : R.a k+(1+P*k)*R.b k ≡ R.a 0+R.b 0 [MOD f] := by
      simpa only [Nat.one_mul] using ac.add (pn.mul bc)
    exact Nat.modEq_zero_iff_dvd.mp (weighted.symm.trans (Nat.modEq_zero_iff_dvd.mpr (off.trans h)))

private theorem common_modulus (rs : List Rule) :
    ∃ m : ℕ, 0<m ∧ ∀ R∈rs, ruleModulus R∣m := by
  induction rs with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons R rs ih =>
    obtain ⟨m,hm,all⟩ := ih
    refine ⟨ruleModulus R*m,Nat.mul_pos (ruleModulus_pos R) hm,?_⟩
    intro S h
    rcases List.mem_cons.mp h with eqn|h
    · subst S; exact dvd_mul_right _ _
    · exact (all S h).trans (dvd_mul_left _ _)

theorem finite_bank_prime_escape (rs : List Rule) {P : ℕ} (hP : 0<P) (bound : ℕ) :
    ∃ p k : ℕ, p.Prime ∧ bound<p ∧ p=1+P*k ∧ ∀ R∈rs, ¬succeeds R p k := by
  obtain ⟨m,hm,all⟩ := common_modulus rs
  obtain ⟨p,hp,gt,pc⟩ := Nat.exists_prime_gt_modEq_one bound (ne_of_gt (Nat.mul_pos hP hm))
  obtain ⟨t,et⟩ := pc.symm.dvd'
  have large := hp.two_le
  have name : p=1+P*(m*t) := by
    have assoc : (P*m)*t=P*(m*t) := Nat.mul_assoc _ _ _
    omega
  refine ⟨p,m*t,hp,gt,name,?_⟩
  intro R hr
  rw [name]
  exact excludes_progression R ((all R hr).trans (dvd_mul_right m t)) P

theorem polynomial_preserves_zero (g : Polynomial ℕ) : PreservesZero (fun k => g.eval k) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    intro k
    simpa only [Polynomial.eval_add] using (hp k).add (hq k)
  | monomial n r =>
    intro k
    have raw : k ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl k)
    simpa only [Polynomial.eval_monomial] using (raw.pow n).mul_left r

structure PolynomialRule where
  x : Polynomial ℕ
  a : Polynomial ℕ
  b : Polynomial ℕ
  positive : 0<x.eval 0

def PolynomialRule.toRule (R : PolynomialRule) : Rule :=
  ⟨(fun k => R.x.eval k),(fun k => R.a.eval k),(fun k => R.b.eval k),R.positive,polynomial_preserves_zero _,
    polynomial_preserves_zero _,polynomial_preserves_zero _⟩

theorem finite_polynomial_bank_prime_escape (rs : List PolynomialRule) {P : ℕ}
    (hP : 0<P) (bound : ℕ) :
    ∃ p k : ℕ, p.Prime ∧ bound<p ∧ p=1+P*k ∧ ∀ R∈rs, ¬succeeds R.toRule p k := by
  obtain ⟨p,k,hp,gt,name,esc⟩ := finite_bank_prime_escape (rs.map PolynomialRule.toRule) hP bound
  exact ⟨p,k,hp,gt,name,fun R hr => esc R.toRule (List.mem_map.mpr ⟨R,hr,rfl⟩)⟩

end SierpinskiFiniteBank
