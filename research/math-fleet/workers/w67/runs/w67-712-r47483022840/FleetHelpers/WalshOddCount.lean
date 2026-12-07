prelude
import FleetHelpers.WalshRectangles

namespace FleetHelpers.WalshOrthogonality

theorem unit_sign (n : Nat) (x y : Word n) :
    sign n x y = 1 ∨ sign n x y = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    rcases ih x y with e | e <;> cases a <;> cases b <;> simp [sign, e]

private theorem unit_mul {a b : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem unit_rectangle (n : Nat) (x y z w : Word n) :
    rectangle n x y z w = 1 ∨ rectangle n x y z w = -1 :=
  unit_mul (unit_mul (unit_sign n x z) (unit_sign n y z))
    (unit_mul (unit_sign n x w) (unit_sign n y w))

def odd (n : Nat) (x y z w : Word n) : Int :=
  if rectangle n x y z w = -1 then 1 else 0

theorem balance (n : Nat) (x y z w : Word n) :
    2 * odd n x y z w + rectangle n x y z w = 1 := by
  rcases unit_rectangle n x y z w with e | e <;> simp [odd, e]

theorem total_add (n : Nat) (f g : Word n → Int) :
    total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

def fourfold (n : Nat) (f : Word n → Word n → Word n → Word n → Int) : Int :=
  total n fun x => total n fun y => total n fun z => total n fun w => f x y z w

/-- Exact number of odd rectangles among all ordered draws with repetition. -/
theorem twice_odd (n : Nat) :
    2 * fourfold n (odd n) =
    size n * (size n * (size n * size n)) - size n * (size n * size n) := by
  have pointwise : (fun x y z w : Word n => 2 * odd n x y z w + rectangle n x y z w) =
      (fun _ _ _ _ : Word n => (1 : Int)) := by
    funext x y z w
    exact balance n x y z w
  have h := congrArg (fourfold n) pointwise
  simp only [fourfold, total_add, total_mul, total_const, rectangle_total, Int.mul_one] at h
  change 2 * fourfold n (odd n) + size n * (size n * size n) =
    size n * (size n * (size n * size n)) at h
  omega

#print axioms twice_odd
end FleetHelpers.WalshOrthogonality
