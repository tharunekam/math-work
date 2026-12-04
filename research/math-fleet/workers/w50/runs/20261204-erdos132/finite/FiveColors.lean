module

public import PlanarGram
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section
namespace Erdos132.FiveColors

open Finset Erdos132.PlanarGram
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

@[expose] def edgeAt : Fin 10 → Fin 5 × Fin 5 := ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
@[expose] def edgeIndex : Fin 5 → Fin 5 → Fin 10 := ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]
@[expose] def quads : Fin 5 → Fin 4 → Fin 5 := ![![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 4], ![0, 2, 3, 4], ![1, 2, 3, 4]]
@[expose] def partitions : Fin 10 → Fin 5 → Fin 5 := ![![0, 1, 2, 3, 4], ![0, 2, 1, 3, 4], ![0, 3, 1, 2, 4], ![0, 4, 1, 2, 3], ![1, 2, 0, 3, 4], ![1, 3, 0, 2, 4], ![1, 4, 0, 2, 3], ![2, 3, 0, 1, 4], ![2, 4, 0, 1, 3], ![3, 4, 0, 1, 2]]

inductive Shape where
  | one | threeA | quadratic | other | threeB | quadraticB | two | allLight | oneThirdA | oneThirdB | half
  deriving DecidableEq
inductive Kind where
  | one | three | two | half | quad | other
  deriving DecidableEq

@[expose] def shape : Bool → Bool → Bool → Bool → Bool → Bool → Shape
  | false, false, false, false, false, false => .one
  | false, false, false, false, false, true => .threeA
  | false, false, false, false, true, false => .threeA
  | false, false, false, false, true, true => .quadratic
  | false, false, false, true, false, false => .threeA
  | false, false, false, true, false, true => .quadratic
  | false, false, false, true, true, false => .quadratic
  | false, false, false, true, true, true => .threeB
  | false, false, true, false, false, false => .threeA
  | false, false, true, false, false, true => .quadratic
  | false, false, true, false, true, false => .quadratic
  | false, false, true, false, true, true => .oneThirdA
  | false, false, true, true, false, false => .two
  | false, false, true, true, false, true => .other
  | false, false, true, true, true, false => .other
  | false, false, true, true, true, true => .quadraticB
  | false, true, false, false, false, false => .threeA
  | false, true, false, false, false, true => .quadratic
  | false, true, false, false, true, false => .two
  | false, true, false, false, true, true => .other
  | false, true, false, true, false, false => .quadratic
  | false, true, false, true, false, true => .oneThirdA
  | false, true, false, true, true, false => .other
  | false, true, false, true, true, true => .quadraticB
  | false, true, true, false, false, false => .quadratic
  | false, true, true, false, false, true => .threeB
  | false, true, true, false, true, false => .other
  | false, true, true, false, true, true => .quadraticB
  | false, true, true, true, false, false => .other
  | false, true, true, true, false, true => .quadraticB
  | false, true, true, true, true, false => .half
  | false, true, true, true, true, true => .oneThirdB
  | true, false, false, false, false, false => .threeA
  | true, false, false, false, false, true => .two
  | true, false, false, false, true, false => .quadratic
  | true, false, false, false, true, true => .other
  | true, false, false, true, false, false => .quadratic
  | true, false, false, true, false, true => .other
  | true, false, false, true, true, false => .oneThirdA
  | true, false, false, true, true, true => .quadraticB
  | true, false, true, false, false, false => .quadratic
  | true, false, true, false, false, true => .other
  | true, false, true, false, true, false => .threeB
  | true, false, true, false, true, true => .quadraticB
  | true, false, true, true, false, false => .other
  | true, false, true, true, false, true => .half
  | true, false, true, true, true, false => .quadraticB
  | true, false, true, true, true, true => .oneThirdB
  | true, true, false, false, false, false => .quadratic
  | true, true, false, false, false, true => .other
  | true, true, false, false, true, false => .other
  | true, true, false, false, true, true => .half
  | true, true, false, true, false, false => .threeB
  | true, true, false, true, false, true => .quadraticB
  | true, true, false, true, true, false => .quadraticB
  | true, true, false, true, true, true => .oneThirdB
  | true, true, true, false, false, false => .oneThirdA
  | true, true, true, false, false, true => .quadraticB
  | true, true, true, false, true, false => .quadraticB
  | true, true, true, false, true, true => .oneThirdB
  | true, true, true, true, false, false => .quadraticB
  | true, true, true, true, false, true => .oneThirdB
  | true, true, true, true, true, false => .oneThirdB
  | true, true, true, true, true, true => .allLight

@[expose] def kind : Shape → Kind
  | .one => .one
  | .threeA => .three
  | .quadratic => .quad
  | .other => .other
  | .threeB => .three
  | .quadraticB => .quad
  | .two => .two
  | .allLight => .other
  | .oneThirdA => .other
  | .oneThirdB => .other
  | .half => .half

@[expose] def factor (x : ℝ) : Shape → ℝ
  | .one => 4
  | .threeA => -2*x*(x-3)
  | .quadratic => -2*(x^2-4*x+1)
  | .other => -2*(x+1)*(x^2-3*x+1)
  | .threeB => -2*x^2*(x-3)
  | .quadraticB => -2*x*(x^2-4*x+1)
  | .two => -4*x^2*(x-2)
  | .allLight => 4*x^3
  | .oneThirdA => 2*(3*x-1)
  | .oneThirdB => 2*x*(3*x-1)
  | .half => 4*(2*x-1)

@[expose] def weight (b : Bool) (x : ℝ) : ℝ := if b then x else 1

theorem shape_eq (a b c d e f : Bool) (x : ℝ) :
    gramPolynomial (weight a x) (weight b x) (weight c x)
      (weight d x) (weight e x) (weight f x) = factor x (shape a b c d e f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [weight,shape,factor,gramPolynomial] <;> ring

@[expose] def constraint (x : ℝ) : Kind → Prop
  | .one => False
  | .three => x=3
  | .two => x=2
  | .half => 2*x=1
  | .quad => x^2-4*x+1=0
  | .other => True

theorem constr_of_zero (s : Shape) (x : ℝ) (hx : 0<x) (h : factor x s=0) :
    constraint x (kind s) := by
  cases s <;> simp only [factor,kind,constraint] at * <;> try trivial
  all_goals
    simp [mul_eq_zero, hx.ne', pow_ne_zero _ hx.ne'] at h <;> linarith

@[expose] def quadShape (f : Fin 10 → Bool) (i : Fin 5) : Shape :=
  let q := quads i
  let z := fun a b => f (edgeIndex (q a) (q b))
  shape (z 0 1) (z 0 2) (z 0 3) (z 1 2) (z 1 3) (z 2 3)

@[expose] def twins (f : Fin 10 → Bool) (k : Fin 10) : Bool :=
  let q := partitions k
  let z := fun a b => !(f (edgeIndex (q a) (q b)))
  z 0 2 && z 0 3 && z 0 4 && z 1 2 && z 1 3 && z 1 4

@[expose] def occurs (f : Fin 10 → Bool) (s : Kind) : Prop := ∃ i : Fin 5, kind (quadShape f i) = s

@[expose] def witness (f : Fin 10 → Bool) : Prop :=
  (∃ k : Fin 10, twins f k = true) ∨ occurs f .one ∨
    (occurs f .quad ∧ (occurs f .three ∨ occurs f .two ∨ occurs f .half))

instance (f : Fin 10 → Bool) (s : Kind) : Decidable (occurs f s) :=
  inferInstanceAs (Decidable (∃ i : Fin 5, kind (quadShape f i) = s))
instance (f : Fin 10 → Bool) : Decidable (witness f) :=
  inferInstanceAs (Decidable ((∃ k : Fin 10, twins f k = true) ∨ occurs f .one ∨
    (occurs f .quad ∧ (occurs f .three ∨ occurs f .two ∨ occurs f .half))))

private theorem block0 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, false, false, false, f, g, h, i, j] := by decide
private theorem block1 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, false, false, true, f, g, h, i, j] := by decide
private theorem block2 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, false, true, false, f, g, h, i, j] := by decide
private theorem block3 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, false, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, false, true, true, f, g, h, i, j] := by decide
private theorem block4 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, true, false, false, f, g, h, i, j] := by decide
private theorem block5 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, true, false, true, f, g, h, i, j] := by decide
private theorem block6 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, true, true, false, f, g, h, i, j] := by decide
private theorem block7 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, false, true, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, false, true, true, true, f, g, h, i, j] := by decide
private theorem block8 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, false, false, false, f, g, h, i, j] := by decide
private theorem block9 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, false, false, true, f, g, h, i, j] := by decide
private theorem block10 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, false, true, false, f, g, h, i, j] := by decide
private theorem block11 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, false, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, false, true, true, f, g, h, i, j] := by decide
private theorem block12 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, true, false, false, f, g, h, i, j] := by decide
private theorem block13 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, true, false, true, f, g, h, i, j] := by decide
private theorem block14 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, true, true, false, f, g, h, i, j] := by decide
private theorem block15 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![false, true, true, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![false, true, true, true, true, f, g, h, i, j] := by decide
private theorem block16 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, false, false, false, f, g, h, i, j] := by decide
private theorem block17 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, false, false, true, f, g, h, i, j] := by decide
private theorem block18 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, false, true, false, f, g, h, i, j] := by decide
private theorem block19 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, false, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, false, true, true, f, g, h, i, j] := by decide
private theorem block20 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, true, false, false, f, g, h, i, j] := by decide
private theorem block21 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, true, false, true, f, g, h, i, j] := by decide
private theorem block22 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, true, true, false, f, g, h, i, j] := by decide
private theorem block23 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, false, true, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, false, true, true, true, f, g, h, i, j] := by decide
private theorem block24 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, false, false, false, f, g, h, i, j] := by decide
private theorem block25 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, false, false, true, f, g, h, i, j] := by decide
private theorem block26 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, false, true, false, f, g, h, i, j] := by decide
private theorem block27 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, false, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, false, true, true, f, g, h, i, j] := by decide
private theorem block28 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, false, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, true, false, false, f, g, h, i, j] := by decide
private theorem block29 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, false, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, true, false, true, f, g, h, i, j] := by decide
private theorem block30 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, true, false, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, true, true, false, f, g, h, i, j] := by decide
private theorem block31 : ∀ f g h i j : Bool,
    ((univ : Finset (Fin 10)).filter (fun k => ![true, true, true, true, true, f, g, h, i, j] k = true)).card ≤ 4 →
    witness ![true, true, true, true, true, f, g, h, i, j] := by decide

theorem exhaustive (f : Fin 10 → Bool)
    (hl : ((univ : Finset (Fin 10)).filter (fun k => f k = true)).card ≤ 4) : witness f := by
  have cases10 (a b c d e f g h i j : Bool) :
      ((univ : Finset (Fin 10)).filter (fun k => ![a, b, c, d, e, f, g, h, i, j] k = true)).card ≤ 4 →
      witness ![a, b, c, d, e, f, g, h, i, j] := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e
    · exact block0 f g h i j
    · exact block1 f g h i j
    · exact block2 f g h i j
    · exact block3 f g h i j
    · exact block4 f g h i j
    · exact block5 f g h i j
    · exact block6 f g h i j
    · exact block7 f g h i j
    · exact block8 f g h i j
    · exact block9 f g h i j
    · exact block10 f g h i j
    · exact block11 f g h i j
    · exact block12 f g h i j
    · exact block13 f g h i j
    · exact block14 f g h i j
    · exact block15 f g h i j
    · exact block16 f g h i j
    · exact block17 f g h i j
    · exact block18 f g h i j
    · exact block19 f g h i j
    · exact block20 f g h i j
    · exact block21 f g h i j
    · exact block22 f g h i j
    · exact block23 f g h i j
    · exact block24 f g h i j
    · exact block25 f g h i j
    · exact block26 f g h i j
    · exact block27 f g h i j
    · exact block28 f g h i j
    · exact block29 f g h i j
    · exact block30 f g h i j
    · exact block31 f g h i j
  have hfun : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] := by funext i; fin_cases i <;> rfl
  rw [hfun] at hl ⊢
  exact cases10 _ _ _ _ _ _ _ _ _ _ hl

end Erdos132.FiveColors

#print axioms Erdos132.FiveColors.exhaustive
