import EgyptianRationalPolynomial
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Integer values of a rational function coincide eventually with its
polynomial quotient. The discarded proper remainder has a bounded common
denominator at integral arguments and tends to zero after scaling. -/

open Filter
open scoped Topology

namespace EgyptianPolynomialRigidity

private theorem clear_values (g : Polynomial ℚ) :
    ∃d : ℕ, 0<d ∧ ∀k : ℕ, ∃z : ℤ, (d:ℚ)*g.eval (k:ℚ)=z := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,hd,pd⟩ := hp
    obtain ⟨e,he,qe⟩ := hq
    refine ⟨d*e,Nat.mul_pos hd he,?_⟩
    intro k
    obtain ⟨u,eu⟩ := pd k
    obtain ⟨v,ev⟩ := qe k
    refine ⟨(e:ℤ)*u+(d:ℤ)*v,?_⟩
    calc
      ((d*e:ℕ):ℚ)*(p+q).eval (k:ℚ)=(e:ℚ)*((d:ℚ)*p.eval (k:ℚ))+(d:ℚ)*((e:ℚ)*q.eval (k:ℚ)) := by
        rw [Polynomial.eval_add]; push_cast; ring
      _ = _ := by rw [eu,ev]; push_cast; ring
  | monomial i c =>
    refine ⟨c.den,c.den_pos,?_⟩
    intro k
    refine ⟨c.num*(k:ℤ)^i,?_⟩
    calc
      (c.den:ℚ)*(Polynomial.monomial i c).eval (k:ℚ)=(c.den*c)*(k:ℚ)^i := by
        rw [Polynomial.eval_monomial]; ring
      _ = _ := by rw [Rat.den_mul_eq_num]; push_cast; ring

/-- At every sufficiently large natural input where the rational function
is defined and integral, its value is that of its polynomial quotient. -/
theorem integer_ratio_eventually_agrees (a b : Polynomial ℚ) :
    ∃K : ℕ, ∀k : ℕ, K<k → b.eval (k:ℚ)≠0 → (∃z : ℤ, a.eval (k:ℚ)/b.eval (k:ℚ)=z) →
      a.eval (k:ℚ)/b.eval (k:ℚ)=(a/b).eval (k:ℚ) := by
  by_cases bz : b=0
  · exact ⟨0,fun k _ ne _ => False.elim (ne (by simp [bz]))⟩
  let H := a/b
  let R := a%b
  obtain ⟨D,dpos,integer⟩ := clear_values H
  have lim : Tendsto (fun x : ℚ => (D:ℚ)*(R.eval x/b.eval x)) atTop (𝓝 0) := by
    have weak := R.div_tendsto_atTop_zero_of_degree_lt b (Polynomial.degree_mod_lt a bz)
    simpa only [mul_zero] using weak.const_mul (D:ℚ)
  have around : Set.Ioo (-1:ℚ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨T,small⟩ := Filter.eventually_atTop.mp (lim.eventually around)
  obtain ⟨K,hK⟩ := exists_nat_gt T
  refine ⟨K,?_⟩
  rintro k large den ⟨u,eu⟩
  obtain ⟨v,ev⟩ := integer k
  have div : b.eval (k:ℚ)*H.eval (k:ℚ)+R.eval (k:ℚ)=a.eval (k:ℚ) := by
    have h:=congrArg (fun p : Polynomial ℚ => p.eval (k:ℚ)) (EuclideanDomain.div_add_mod a b)
    simpa only [Polynomial.eval_add,Polynomial.eval_mul,H,R] using h
  have formula : a.eval (k:ℚ)/b.eval (k:ℚ)=H.eval (k:ℚ)+R.eval (k:ℚ)/b.eval (k:ℚ) := by
    apply (div_eq_iff den).mpr
    rw [←div]
    field_simp [den] <;> ring
  have frac : (D:ℚ)*(R.eval (k:ℚ)/b.eval (k:ℚ))=(((D:ℤ)*u-v:ℤ):ℚ) := by
    calc
      _ = (D:ℚ)*(a.eval (k:ℚ)/b.eval (k:ℚ)-H.eval (k:ℚ)) := by rw [formula]; ring
      _ = _ := by rw [eu,mul_sub,ev]; push_cast; ring
  have interval := small (k:ℚ) (hK.le.trans (by exact_mod_cast large.le))
  change -1<(D:ℚ)*(R.eval (k:ℚ)/b.eval (k:ℚ)) ∧ (D:ℚ)*(R.eval (k:ℚ)/b.eval (k:ℚ))<1 at interval
  rw [frac] at interval
  have q₁ : (-1:ℤ)<(D:ℤ)*u-v := by exact_mod_cast interval.1
  have q₂ : (D:ℤ)*u-v<1 := by exact_mod_cast interval.2
  have eqn : (D:ℤ)*u-v=0 := by omega
  rw [eqn,Int.cast_zero] at frac
  have dn : (D:ℚ)≠0 := by exact_mod_cast (ne_of_gt dpos)
  have zero := (mul_eq_zero.mp frac).resolve_left dn
  simpa only [zero,add_zero,H] using formula

structure RationalFormula where
  num : Polynomial ℚ
  den : Polynomial ℚ

noncomputable def RationalFormula.value (F : RationalFormula) (k : ℕ) : ℚ := F.num.eval (k:ℚ)/F.den.eval (k:ℚ)
noncomputable def RationalFormula.quotient (F : RationalFormula) : Polynomial ℚ := F.num/F.den

noncomputable def ratioSum : List RationalFormula → ℕ → ℝ
  | [], _ => 0
  | F::Fs, k => ((F.value k:ℝ))⁻¹+ratioSum Fs k

noncomputable def ratioHits (Fs : List RationalFormula) (m P : ℕ) (k : ℕ) : Prop :=
  (∀F∈Fs, F.den.eval (k:ℚ)≠0 ∧ ∃ z : ℤ, 0<z ∧ F.value k=z) ∧
    ratioSum Fs k=(m:ℝ)/(1+(P:ℝ)*k)

private theorem list_agrees (Fs : List RationalFormula) :
    ∃ K : ℕ, ∀k : ℕ, K<k → ∀F∈Fs, F.den.eval (k:ℚ)≠0 →
      (∃z : ℤ, F.value k=z) → F.value k=F.quotient.eval (k:ℚ) := by
  induction Fs with
  | nil => exact ⟨0,by simp⟩
  | cons F Fs ih =>
    obtain ⟨A,first⟩ := integer_ratio_eventually_agrees F.num F.den
    obtain ⟨B,later⟩ := ih
    refine ⟨max A B,?_⟩
    intro k gt G mem
    rcases List.mem_cons.mp mem with e|e
    · subst G; exact first k (lt_of_le_of_lt (le_max_left _ _) gt)
    · exact later k (lt_of_le_of_lt (le_max_right _ _) gt) G e

theorem quotient_eval_real (F : RationalFormula) (k : ℕ) :
    (F.quotient.map (algebraMap ℚ ℝ)).eval (k:ℝ)=((F.quotient.eval (k:ℚ):ℚ):ℝ) := by
  simpa using Polynomial.eval_map_apply (p:=F.quotient) (algebraMap ℚ ℝ) (k:ℚ)

theorem ratio_sum_agrees (Fs : List RationalFormula) (k : ℕ)
    (all : ∀F∈Fs, F.value k=F.quotient.eval (k:ℚ)) :
    reciprocalSum (functions (realPolys (Fs.map RationalFormula.quotient))) k=ratioSum Fs k := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
    change ((F.quotient.map (algebraMap ℚ ℝ)).eval (k:ℝ))⁻¹+
      reciprocalSum (functions (realPolys (Fs.map RationalFormula.quotient))) k=
        ((F.value k:ℝ))⁻¹+ratioSum Fs k
    rw [quotient_eval_real,←all F (by simp),ih (fun G hG => all G (by simp [hG]))]

private theorem ratio_hits_transfer (Fs : List RationalFormula) :
    ∃ K : ℕ, ∀ k : ℕ, K<k → ∀m P : ℕ, ratioHits Fs m P k →
      rationalHits (Fs.map RationalFormula.quotient) m P k := by
  obtain ⟨K,all⟩ := list_agrees Fs
  refine ⟨K,?_⟩
  rintro k gt m P ⟨vals,eqn⟩
  have trueVal : ∀F∈Fs, F.value k=F.quotient.eval (k:ℚ) := by
    intro F hF
    obtain ⟨dn,z,_,ez⟩ := vals F hF
    exact all k gt F hF dn ⟨z,ez⟩
  refine ⟨?_,?_,(ratio_sum_agrees Fs k trueVal).trans eqn⟩
  · intro q mem
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,z,_,ez⟩ := vals F hF
    exact ⟨z,(trueVal F hF).symm.trans ez⟩
  · intro q mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,z,zp,ez⟩ := vals F hF
    rw [quotient_eval_real,←trueVal F hF,ez]
    exact_mod_cast zp

private theorem ratio_bank_transfer (bank : List (List RationalFormula)) :
    ∃K : ℕ, ∀k : ℕ, K<k → ∀Fs∈bank, ∀m P : ℕ, ratioHits Fs m P k →
      rationalHits (Fs.map RationalFormula.quotient) m P k := by
  induction bank with
  | nil => exact ⟨0,by simp⟩
  | cons Fs rest ih =>
    obtain ⟨A,front⟩ := ratio_hits_transfer Fs
    obtain ⟨B,back⟩ := ih
    refine ⟨max A B,?_⟩
    intro k gt Gs h
    rcases List.mem_cons.mp h with e|e
    · subst Gs; exact front k (lt_of_le_of_lt (le_max_left _ _) gt)
    · exact back k (lt_of_le_of_lt (le_max_right _ _) gt) Gs e

/-- A single positive modulus misses every bank member on its entire eventual
multiple-index class. In particular the missed prime inputs include the
entire eventual prime progression 1 modulo P*D. -/
theorem rational_function_bank_escape_progression (bank : List (List RationalFormula)) {m P : ℕ}
    (hm : 0 < m) (sizes : ∀Fs∈bank, Fs.length < m) :
    ∃ D K : ℕ, 0<D ∧ ∀k : ℕ, K<k → D∣k → ∀Fs∈bank, ¬ratioHits Fs m P k := by
  obtain ⟨A,transfer⟩ := ratio_bank_transfer bank
  let qs := bank.map (fun Fs => Fs.map RationalFormula.quotient)
  have lengths : ∀ps∈qs, (ps.length:ℝ) < m := by
    intro ps h
    obtain ⟨Fs,hF,rfl⟩ := List.mem_map.mp h
    simp only [List.length_map]
    exact_mod_cast sizes Fs hF
  obtain ⟨D,B,hD,avoid⟩ := bank_progression qs (P:=(P:ℝ))
    (by exact_mod_cast (show 1 ≤ m from hm)) (by positivity) lengths
  refine ⟨D,max A B,hD,?_⟩
  intro k gt div Fs mem hit
  exact avoid k (lt_of_le_of_lt (le_max_right _ _) gt) div _ (List.mem_map.mpr ⟨Fs,mem,rfl⟩)
    (transfer k (lt_of_le_of_lt (le_max_left _ _) gt) Fs mem m P hit)

theorem rational_function_bank_prime_escape (bank : List (List RationalFormula)) {m P : ℕ}
    (hm : 0 < m) (hP : 0<P) (sizes : ∀Fs∈bank, Fs.length < m) (bound : ℕ) :
    ∃ p k : ℕ, p.Prime ∧ bound<p ∧ p=1+P*k ∧ ∀Fs∈bank, ¬ratioHits Fs m P k := by
  obtain ⟨K,transfer⟩ := ratio_bank_transfer bank
  let qs := bank.map (fun Fs => Fs.map RationalFormula.quotient)
  have lengths : ∀ps∈qs, ps.length < m := by
    intro ps h
    obtain ⟨Fs,hF,rfl⟩ := List.mem_map.mp h
    simpa using sizes Fs hF
  obtain ⟨p,k,hpr,gt,eqn,no⟩ := rational_polynomial_bank_prime_escape qs hm hP lengths
    (max bound (1+P*K))
  have bg := lt_of_le_of_lt (le_max_right _ _) gt
  have idx : K<k := by
    by_contra! le
    have bad := Nat.mul_le_mul_left P le
    omega
  refine ⟨p,k,hpr,lt_of_le_of_lt (le_max_left _ _) gt,eqn,?_⟩
  intro Fs hFs hit
  exact no _ (List.mem_map.mpr ⟨Fs,hFs,rfl⟩) (transfer k idx Fs hFs m P hit)

end EgyptianPolynomialRigidity
