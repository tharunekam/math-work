import PolicyRadix

/-! Specialize the common diagonal selector row algebraically. Each such row
needs only a scalar comparison; general rows still verify both exact
certificates against the full coefficient forms. -/
namespace W22Vega13.AffineSparseRows
open scoped BigOperators
open QuadraticCertificate AffineCodec AffineCapacity

inductive Expr (m : ℕ) where
  | diag (v : ℕ)
  | general (lo hi : Implication m)

def coefficients {m : ℕ} (f : Fin m → Linear 13) (i : Fin 13) : Expr m → Linear 13
  | .diag v => basis v i
  | .general a _ => fun j => numerator f a j / (a.denominator : ℤ)

def checkRowExpr {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Expr m → Bool
  | .diag v => decide (v ≤ D)
  | .general a b =>
    let r := coefficients f i (.general a b)
    checkRow f r a && checkRow f (fun j => basis D i j-r j) b

theorem sound_row {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Expr m)
    (x : Fin 13 → ℝ) (hx : ∀ j, 0 ≤ x j) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkRowExpr f D i r = true) :
    0 ≤ evalLinear (coefficients f i r) x ∧ evalLinear (coefficients f i r) x ≤ (D : ℝ) * x i := by
  cases r with
  | diag v =>
    simp only [coefficients, eval_basis]
    have he : v ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast he) (hx _)⟩
  | general a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hc
    let row := coefficients f i (.general a b)
    have hl := checkRow_sound f row a x hx hf ha
    have hu := checkRow_sound f (upperRow (fun _ => row) D i) b x hx hf hb
    rw [eval_upperRow] at hu
    exact ⟨hl, sub_nonneg.mp hu⟩

structure Program (m : ℕ) where
  D : ℕ
  a : ℕ
  row : Fin 13 → Expr m

def matrix {m : ℕ} (f : Fin m → Linear 13) (p : Program m) : Quadratic 13 :=
  fun i => coefficients f i (p.row i)

def checkProgram {m : ℕ} (f : Fin m → Linear 13) (p : Program m) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkRowExpr f p.D i (p.row i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix f p i j) = (p.D : ℤ)))

theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Program m)
    (x : Fin 13 → ℝ) (hx : ∀ j, 0 ≤ x j) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkProgram f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix f p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix f p) x i ∧
      AffineSelectors.line (matrix f p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd, h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr, hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => sound_row f p.D i (p.row i) x hx hf (of_decide_eq_true hr i)⟩

def readRow (m D : ℕ) : Reader (Expr m) := do
  match ← readU with
  | 0 => return .diag 0
  | 1 => return .diag D
  | 2 => return .diag (← readU)
  | 3 => return .general (← readImplication m) (← readImplication m)
  | _ => reject

def readProgram (m : ℕ) : Reader (Program m) := do
  let D ← readU
  let a ← readU
  let rows ← repeatRead (readRow m D) 13
  return ⟨D, a, fun i => rows.getD i.val (.diag 0)⟩

def decode (m len v : ℕ) : Program m :=
  match readProgram m (PolicyRadix.bytes len v) with
  | some (p, []) => p
  | _ => ⟨0, 0, fun _ => .diag 0⟩

#print axioms sound
end W22Vega13.AffineSparseRows
