import W863PolynomialPullback
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Pairing

/-! # One-coordinate projection of finite real polynomial sign descriptions

Each coefficient of a univariate test is itself a polynomial in the remaining
coordinates. A separate free variable holds its value while the bound variable
ranges over the real line. This also allows arbitrary real coefficients. -/

namespace W863PolynomialProjection

open W863RCF W863RCF.Helpers W863PolynomialPullback MvPolynomial

variable {σ : Type*} {k : ℕ}

private noncomputable def coefficients (p : Fin k → Polynomial (MvPolynomial σ ℝ)) (t : ℕ) :
    MvPolynomial σ ℝ :=
  if h : t.unpair.1 < k then (p ⟨t.unpair.1, h⟩).coeff t.unpair.2 else 0

private theorem coefficients_pair (p : Fin k → Polynomial (MvPolynomial σ ℝ)) (i : Fin k)
    (d : ℕ) : coefficients p (Nat.pair i.val d) = (p i).coeff d := by
  simp [coefficients, Nat.unpair_pair, i.isLt]

private def variablePow : ℕ → Term
  | 0 => .const 1
  | d + 1 => .mul (variablePow d) (.var 0)

private theorem eval_variablePow (env : ℕ → ℝ) (d : ℕ) :
    (variablePow d).eval env = env 0 ^ d := by
  induction d with
  | zero => simp [variablePow, Term.eval]
  | succ d ih => simp only [variablePow, Term.eval, ih, pow_succ]

/-- The sum of the first d monomials in a coefficient-indexed polynomial. -/
private def polynomialTerm (i : ℕ) : ℕ → Term
  | 0 => .const 0
  | d + 1 => .add (polynomialTerm i d)
      (.mul (.var (Nat.pair i d + 1)) (variablePow d))

private theorem eval_polynomialTerm (p : Fin k → Polynomial (MvPolynomial σ ℝ)) (i : Fin k)
    (d : ℕ) (x : σ → ℝ) (y : ℝ) :
    (polynomialTerm i.val d).eval (cons y (fun t => eval x (coefficients p t))) =
      ∑ a ∈ Finset.range d, eval x ((p i).coeff a) * y ^ a := by
  induction d with
  | zero => simp [polynomialTerm, Term.eval]
  | succ d ih =>
    simp only [polynomialTerm, Term.eval, ih, eval_variablePow, cons, coefficients_pair,
      Finset.sum_range_succ]

private theorem eval_fiberTerm (P : Fin k → MvPolynomial (Option σ) ℝ) (i : Fin k)
    (x : σ → ℝ) (y : ℝ) :
    let p := fun j => optionEquivLeft ℝ σ (P j)
    (polynomialTerm i.val ((p i).natDegree + 1)).eval
      (cons y (fun t => eval x (coefficients p t))) =
      eval (fun j => j.elim y x) (P i) := by
  dsimp only
  rw [eval_polynomialTerm, optionEquivLeft_elim_eval, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range]

private theorem term_sign (t : Term) (s : SignType) :
    QFDefinable (fun a => SignType.sign (t.eval a) = s) := by
  cases s with
  | zero =>
    exact (QFDefinable.of_formula (.eq t (.const 0)) trivial).congr fun a => by
      simp [Formula.Holds, Term.eval, sign_eq_zero_iff]
  | neg =>
    exact (QFDefinable.of_formula (.lt t (.const 0)) trivial).congr fun a => by
      simp [Formula.Holds, Term.eval, sign_eq_neg_one_iff]
  | pos =>
    exact (QFDefinable.of_formula (.lt (.const 0) t) trivial).congr fun a => by
      simp [Formula.Holds, Term.eval, sign_eq_one_iff]

private theorem sign_table (t : Fin k → Term) (accept : (Fin k → SignType) → Prop) :
    QFDefinable (fun a => accept (fun i => SignType.sign ((t i).eval a))) := by
  classical
  have table : QFDefinable (fun a => ∃ v : Fin k → SignType,
      accept v ∧ ∀ i, SignType.sign ((t i).eval a) = v i) :=
    QFDefinable.exists_finite _ fun v => (QFDefinable.constant (accept v)).and
      (QFDefinable.forall_finite _ fun i => term_sign (t i) (v i))
  apply table.congr
  intro a
  constructor
  · rintro ⟨v, hv, he⟩
    exact (funext he).symm ▸ hv
  · intro h
    exact ⟨_, h, fun _ => rfl⟩

/-- Project one real coordinate from a finite family of polynomial sign tests.
The coefficient ring is ℝ and the remaining coordinate type is arbitrary. -/
theorem exists_coordinate {A : (Option σ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x : σ → ℝ => ∃ y : ℝ, A (fun j => j.elim y x)) := by
  obtain ⟨k, P, accept, ha⟩ := hA
  let p := fun i => optionEquivLeft ℝ σ (P i)
  let t := fun i : Fin k => polynomialTerm i.val ((p i).natDegree + 1)
  obtain ⟨φ, _, hφ⟩ := sign_table t accept
  apply (qf_pullback (coefficients p) (projection φ) (isQF_projection φ)).congr
  intro x
  rw [holds_projection]
  apply exists_congr
  intro y
  refine (hφ _).trans (Iff.trans ?_ (ha _).symm)
  have h (i : Fin k) : (t i).eval (cons y (fun j => eval x (coefficients p j))) =
      eval (fun j => j.elim y x) (P i) := eval_fiberTerm P i x y
  simp only [h]

/-- Universal real quantification over the same coordinate. -/
theorem forall_coordinate {A : (Option σ → ℝ) → Prop} (hA : Presented A) :
    Presented (fun x : σ → ℝ => ∀ y : ℝ, A (fun j => j.elim y x)) := by
  classical
  have complement {τ : Type*} {B : (τ → ℝ) → Prop} (hB : Presented B) :
      Presented (fun x => ¬ B x) := by
    obtain ⟨l, P, accept, h⟩ := hB
    exact ⟨l, P, fun z => ¬ accept z, fun x => not_congr (h x)⟩
  apply (complement (exists_coordinate (complement hA))).congr
  intro x
  simp only [not_exists, not_not]

end W863PolynomialProjection
