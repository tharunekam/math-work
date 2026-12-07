prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.WalshOrthogonality

/-- Binary words of a fixed length, in low bit first order. -/
@[reducible] def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def total : (n : Nat) → (Word n → Int) → Int
  | 0, f => f ()
  | n+1, f => total n (fun z => f (false,z)) + total n (fun z => f (true,z))

/-- The sign of the binary inner product. -/
def sign : (n : Nat) → Word n → Word n → Int
  | 0, _, _ => 1
  | n+1, (a,x), (b,y) =>
    if a && b then -sign n x y else sign n x y

def size : Nat → Int
  | 0 => 1
  | n+1 => size n + size n

theorem size_eq (n : Nat) : size n = ((2^n : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [size, ih, Nat.pow_succ, Nat.mul_two]
    omega

theorem total_neg (n : Nat) (f : Word n → Int) :
    total n (fun z => -f z) = -total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun z => -f (false,z)) + total n (fun z => -f (true,z)) = _
    rw [ih, ih]
    change _ = -(total n (fun z => f (false,z)) + total n (fun z => f (true,z)))
    omega

theorem equal_rows (n : Nat) (x : Word n) :
    total n (fun z => sign n x z * sign n x z) = size n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    cases a <;> simp only [total, sign, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      if_false, if_true, Int.neg_mul_neg, ih, size]

theorem distinct_rows (n : Nat) (x y : Word n) (h : x ≠ y) :
    total n (fun z => sign n x z * sign n y z) = 0 := by
  induction n with
  | zero =>
    cases x
    cases y
    exact False.elim (h rfl)
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    cases a <;> cases b
    · have hxy : x ≠ y := fun e => h (by cases e; rfl)
      simp [total, sign, ih x y hxy]
    · simp only [total, sign, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        if_false, if_true, Int.mul_neg]
      rw [total_neg]
      omega
    · simp only [total, sign, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        if_false, if_true, Int.neg_mul]
      rw [total_neg]
      omega
    · have hxy : x ≠ y := fun e => h (by cases e; rfl)
      simp [total, sign, Int.neg_mul_neg, ih x y hxy]

instance wordDecidableEq (n : Nat) : DecidableEq (Word n) := by
  induction n with
  | zero => exact (inferInstance : DecidableEq Unit)
  | succ n ih =>
    letI : DecidableEq (Word n) := ih
    exact (inferInstance : DecidableEq (Bool × Word n))

theorem total_mul (n : Nat) (a : Int) (f : Word n → Int) :
    total n (fun z => a * f z) = a * total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun z => a * f (false,z)) + total n (fun z => a * f (true,z)) =
      a * (total n (fun z => f (false,z)) + total n (fun z => f (true,z)))
    rw [ih, ih, Int.mul_add]

theorem total_const (n : Nat) (a : Int) : total n (fun _ => a) = size n * a := by
  induction n with
  | zero => change a = 1 * a; simp
  | succ n ih =>
    change total n (fun _ => a) + total n (fun _ => a) = (size n + size n) * a
    rw [ih, Int.add_mul]

theorem total_singleton (n : Nat) (x : Word n) (a : Int) :
    total n (fun y => if x = y then a else 0) = a := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    have same (c : Bool) :
        (fun y : Word n => if ((c,x) : Word (n+1)) = (c,y) then a else 0) =
        (fun y : Word n => if x = y then a else 0) := by
      funext y
      by_cases h : x = y
      · cases h
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun e => h (congrArg Prod.snd e)), if_neg h]
    have diff (c d : Bool) (cd : c ≠ d) :
        (fun y : Word n => if ((c,x) : Word (n+1)) = (d,y) then a else 0) =
        (fun _ : Word n => (0 : Int)) := by
      funext y
      rw [if_neg (fun e => cd (congrArg Prod.fst e))]
    cases b
    · simp only [total]
      rw [same false, diff false true (by decide), ih, total_const]
      omega
    · simp only [total]
      rw [diff true false (by decide), same true, ih, total_const]
      omega

theorem total_mul_right (n : Nat) (a : Int) (f : Word n → Int) :
    total n (fun z => f z * a) = total n f * a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun z => f (false,z) * a) + total n (fun z => f (true,z) * a) =
      (total n (fun z => f (false,z)) + total n (fun z => f (true,z))) * a
    rw [ih, ih, Int.add_mul]

def correlation (n : Nat) (x y : Word n) : Int :=
  total n (fun z => sign n x z * sign n y z)

def rectangle (n : Nat) (x y z w : Word n) : Int :=
  (sign n x z * sign n y z) * (sign n x w * sign n y w)

theorem rectangle_sum (n : Nat) (x y : Word n) :
    total n (fun z => total n (fun w => rectangle n x y z w)) =
      correlation n x y * correlation n x y := by
  simp only [rectangle, total_mul]
  change total n (fun z => (sign n x z * sign n y z) * correlation n x y) = _
  exact total_mul_right n (correlation n x y) (fun z => sign n x z * sign n y z)

theorem rectangle_total (n : Nat) :
    total n (fun x => total n (fun y =>
      total n (fun z => total n (fun w => rectangle n x y z w)))) =
      size n * (size n * size n) := by
  have h (x y : Word n) : correlation n x y * correlation n x y =
      (if x = y then size n * size n else 0) := by
    by_cases e : x = y
    · cases e
      simp [correlation, equal_rows]
    · simp [correlation, distinct_rows n x y e, e]
  simp only [rectangle_sum, h, total_singleton, total_const]

#print axioms equal_rows
#print axioms distinct_rows
#print axioms size_eq
#print axioms rectangle_total
end FleetHelpers.WalshOrthogonality
