import RamseyExpression

namespace Erdos77PascalModel

noncomputable def constructionMaximum (h : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  sSup {n : ℕ | Expr h a b n}

private theorem mass_bounded {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (a b : ℕ) :
    BddAbove {n : ℕ | Expr h a b n} :=
  ⟨(a+b).choose a,fun m hm => (expression_mass_lt_choose B a b m hm).le⟩

theorem maximum_witness {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (a b : ℕ) :
    Expr h a b (constructionMaximum h a b) :=
  Nat.sSup_mem (s:={n : ℕ | Expr h a b n}) ⟨0,Expr.empty a b⟩ (mass_bounded B a b)

theorem Expr.le_maximum {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) {a b n : ℕ}
    (e : Expr h a b n) : n≤constructionMaximum h a b :=
  le_csSup (mass_bounded B a b) e

theorem maximum_pascal {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (a b : ℕ) :
    constructionMaximum h (a+1) (b+1)≤
      constructionMaximum h a (b+1)+constructionMaximum h (a+1) b+1 := by
  by_cases pos : 0<constructionMaximum h (a+1) (b+1)
  · obtain ⟨u,v,red,blue,step⟩ := (maximum_witness B (a+1) (b+1)).split B pos
    change Expr h a (b+1) u at red
    change Expr h (a+1) b v at blue
    have left := red.le_maximum B
    have right := blue.le_maximum B
    omega
  · omega

theorem maximum_join_rows {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (a c b : ℕ) :
    constructionMaximum h a b+constructionMaximum h c b≤constructionMaximum h (a+c) b := by
  have e := Expr.red (maximum_witness B a b) (maximum_witness B c b)
  rw [max_self] at e
  exact e.le_maximum B

theorem maximum_join_cols {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (a b d : ℕ) :
    constructionMaximum h a b+constructionMaximum h a d≤constructionMaximum h a (b+d) := by
  have e := Expr.blue (maximum_witness B a b) (maximum_witness B a d)
  rw [max_self] at e
  exact e.le_maximum B

theorem maximum_lex {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (a b c d : ℕ) :
    constructionMaximum h a b*constructionMaximum h c d≤constructionMaximum h (a*c) (b*d) :=
  (Expr.product (maximum_witness B a b) (maximum_witness B c d)).le_maximum B

theorem maximum_lt_binomial {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (a b : ℕ) :
    constructionMaximum h a b<(a+b).choose a :=
  expression_mass_lt_choose B a b _ (maximum_witness B a b)

/-- Universal property of the least monotone array extending h and the
three construction lower bounds. -/
theorem maximum_le_closed {h : ℕ → ℕ → ℕ} (B : BaseAxioms h) (U : ℕ → ℕ → ℕ)
    (atoms : ∀ a b,h a b≤U a b)
    (widen : ∀ {a b c d},a≤c → b≤d → U a b≤U c d)
    (red : ∀ a b c d,U a b+U c d≤U (a+c) (max b d))
    (blue : ∀ a b c d,U a b+U c d≤U (max a c) (b+d))
    (product : ∀ a b c d,U a b*U c d≤U (a*c) (b*d)) (a b : ℕ) :
    constructionMaximum h a b≤U a b := by
  have bound {x y m : ℕ} (e : Expr h x y m) : m≤U x y := by
    induction e with
    | atom i j => exact atoms i j
    | empty i j => exact Nat.zero_le _
    | widen e hx hy ih => exact ih.trans (widen hx hy)
    | red l r il ir => exact (Nat.add_le_add il ir).trans (red _ _ _ _)
    | blue l r il ir => exact (Nat.add_le_add il ir).trans (blue _ _ _ _)
    | product l r il ir => exact (Nat.mul_le_mul il ir).trans (product _ _ _ _)
  exact bound (maximum_witness B a b)

end Erdos77PascalModel

#print axioms Erdos77PascalModel.maximum_witness
#print axioms Erdos77PascalModel.maximum_pascal
#print axioms Erdos77PascalModel.maximum_join_rows
#print axioms Erdos77PascalModel.maximum_join_cols
#print axioms Erdos77PascalModel.maximum_lex
#print axioms Erdos77PascalModel.maximum_lt_binomial
#print axioms Erdos77PascalModel.maximum_le_closed
