import Std

namespace W163.BilinearFeatures

def bit (b : Bool) : Nat := if b then 1 else 0

def fails (already need0 need1 x0 x1 : Bool) : Bool :=
  ! (already || (need0 && x0) || (need1 && x1))

def exclusiveCount (a b c : Bool) : Nat :=
  bit (fails a b c true false) + bit (fails a b c false true)

def independentCount (a b c : Bool) : Nat :=
  bit (fails a b c false false) + bit (fails a b c false true) +
    bit (fails a b c true false) + bit (fails a b c true true)

-- Counts have denominators 2 and 4 respectively.
theorem one_coordinate (a b c : Bool) :
    2 * exclusiveCount a b c ≤ independentCount a b c := by
  cases a <;> cases b <;> cases c <;> decide

def exclusiveSum : List (Bool × Bool × Bool) → Nat
  | [] => 0
  | (a,b,c) :: xs => exclusiveCount a b c + exclusiveSum xs

def independentSum : List (Bool × Bool × Bool) → Nat
  | [] => 0
  | (a,b,c) :: xs => independentCount a b c + independentSum xs

-- The inequality survives conditioning on an arbitrary finite list of
-- other-coordinate assignments (repetitions also allow integer weights).
theorem conditioned_comparison (rows : List (Bool × Bool × Bool)) :
    2 * exclusiveSum rows ≤ independentSum rows := by
  induction rows with
  | nil => decide
  | cons x xs ih =>
      rcases x with ⟨a,b,c⟩
      have h := one_coordinate a b c
      simp only [exclusiveSum, independentSum]
      omega

-- General abstract bilinear translation, with no choice of basis needed.
theorem translate_bilinear {V : Type} (add : V → V → V)
    (B : V → V → Bool)
    (left : ∀ x y z, B (add x y) z = (B x z ^^ B y z))
    (right : ∀ x y z, B x (add y z) = (B x y ^^ B x z))
    (s a b : V) :
    B (add s a) (add s b) =
      ((B s s ^^ B s b) ^^ (B a s ^^ B a b)) := by
  rw [left s a (add s b), right s s b, right a s b]

theorem translate_isotropic {V : Type} (add : V → V → V)
    (B : V → V → Bool)
    (left : ∀ x y z, B (add x y) z = (B x z ^^ B y z))
    (right : ∀ x y z, B x (add y z) = (B x y ^^ B x z))
    (s a b : V) (hss : B s s = false) (hsb : B s b = false)
    (has : B a s = false) (hab : B a b = false) :
    B (add s a) (add s b) = false := by
  rw [translate_bilinear add B left right s a b, hss, hsb, has, hab] <;> decide

theorem zero_slice {I V : Type} (F : V → (I → Bool) → Bool)
    (B : I → V → V → Bool) (add : V → V → V) (s a b : V)
    (hdiff : add (add s a) (add s b) = add a b)
    (hfeature : ∀ i, B i (add s a) (add s b) = false) :
    F (add (add s a) (add s b)) (fun i => B i (add s a) (add s b)) =
      F (add a b) (fun _ => false) := by
  have h : (fun i => B i (add s a) (add s b)) = (fun _ => false) :=
    funext hfeature
  rw [hdiff, h]

theorem triangle_affine (au av aw xu xv uv : Bool) :
    (((au && xu) ^^ (av && xv)) ^^ (aw && ((xu ^^ xv) ^^ uv))) =
      (((aw && uv) ^^ ((au ^^ aw) && xu)) ^^ ((av ^^ aw) && xv)) := by
  cases au <;> cases av <;> cases aw <;> cases xu <;>
    cases xv <;> cases uv <;> decide

theorem nonconstant_coefficients (a b c : Bool) :
    ((a ^^ c) || (b ^^ c)) = !(decide (a = b) && decide (b = c)) := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms one_coordinate
#print axioms conditioned_comparison
#print axioms translate_bilinear
#print axioms translate_isotropic
#print axioms zero_slice
#print axioms triangle_affine
#print axioms nonconstant_coefficients

end W163.BilinearFeatures
