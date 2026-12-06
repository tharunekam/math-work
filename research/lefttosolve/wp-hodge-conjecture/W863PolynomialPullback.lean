import W863RCF
import Mathlib.Data.Fin.Tuple.Basic

/-! # Real polynomial pullbacks of quantifier-free ordered-ring formulas -/

namespace W863PolynomialPullback

open W863RCF MvPolynomial

variable {σ : Type*}

/-- A finite list of real-coefficient polynomials and a predicate on their signs. -/
def Presented (A : (σ → ℝ) → Prop) : Prop :=
  ∃ k : ℕ, ∃ p : Fin k → MvPolynomial σ ℝ, ∃ accept : (Fin k → SignType) → Prop,
    ∀ x, A x ↔ accept (fun i => SignType.sign (eval x (p i)))

noncomputable def interpret (v : ℕ → MvPolynomial σ ℝ) : Term → MvPolynomial σ ℝ
  | .var i => v i
  | .const z => z
  | .add a b => interpret v a + interpret v b
  | .mul a b => interpret v a * interpret v b
  | .neg a => -interpret v a

theorem eval_interpret (v : ℕ → MvPolynomial σ ℝ) (x : σ → ℝ) (t : Term) :
    eval x (interpret v t) = t.eval (fun i => eval x (v i)) := by
  induction t with
  | var i => rfl
  | const z => exact map_intCast (eval x) z
  | add a b ha hb => exact (map_add (eval x) _ _).trans (congrArg₂ (· + ·) ha hb)
  | mul a b ha hb => exact (map_mul (eval x) _ _).trans (congrArg₂ (· * ·) ha hb)
  | neg a h => exact (map_neg (eval x) _).trans (congrArg Neg.neg h)

theorem Presented.congr {A B : (σ → ℝ) → Prop} (hA : Presented A) (h : ∀ x, A x ↔ B x) :
    Presented B := by
  obtain ⟨k, p, accept, hp⟩ := hA
  exact ⟨k, p, accept, fun x => (h x).symm.trans (hp x)⟩

theorem Presented.imp {A B : (σ → ℝ) → Prop} (hA : Presented A) (hB : Presented B) :
    Presented (fun x => A x → B x) := by
  obtain ⟨m, p, a, hp⟩ := hA
  obtain ⟨n, q, b, hq⟩ := hB
  refine ⟨m + n, Fin.append p q,
    fun z => a (fun i => z (Fin.castAdd n i)) → b (fun i => z (Fin.natAdd m i)), ?_⟩
  intro x
  simpa only [Fin.append_left, Fin.append_right] using imp_congr (hp x) (hq x)

/-- Specializing free variables to arbitrary real polynomials preserves a finite sign description. -/
theorem qf_pullback (v : ℕ → MvPolynomial σ ℝ) (φ : Formula) (hφ : φ.IsQF) :
    Presented (fun x => φ.Holds (fun i => eval x (v i))) := by
  induction φ with
  | lt a b =>
    refine ⟨1, fun _ => interpret v a - interpret v b, fun z => z 0 = -1, ?_⟩
    intro x
    simp only [Formula.Holds, sign_eq_neg_one_iff, map_sub, eval_interpret, sub_neg]
  | eq a b =>
    refine ⟨1, fun _ => interpret v a - interpret v b, fun z => z 0 = 0, ?_⟩
    intro x
    simp only [Formula.Holds, sign_eq_zero_iff, map_sub, eval_interpret, sub_eq_zero]
  | fals => exact ⟨0, Fin.elim0, fun _ => False, fun _ => Iff.rfl⟩
  | imp a b ha hb => exact (ha hφ.1).imp (hb hφ.2)
  | all _ _ => exact False.elim hφ

theorem pullback (v : ℕ → MvPolynomial σ ℝ) (φ : Formula) :
    Presented (fun x => φ.Holds (fun i => eval x (v i))) :=
  (qf_pullback v (qe φ) (isQF_qe φ)).congr fun x => holds_qe φ (fun i => eval x (v i))

end W863PolynomialPullback
