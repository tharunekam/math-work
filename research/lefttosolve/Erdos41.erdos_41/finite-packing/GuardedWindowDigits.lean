module
prelude
public import DigitEdgeCode

@[expose] public section
namespace Erdos41.GuardedWindowDigits

/-- Read the supplied list of positions from high significance to low. -/
def value (radix digits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => digits n + radix n * value radix digits n

theorem sum_three (r a b c : Nat → Nat) (n : Nat) :
    value r (fun i => a i + b i + c i) n =
      value r a n + value r b n + value r c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [value, ih, Nat.mul_add]
    omega

theorem equal_digits (r a b : Nat → Nat) (n : Nat) :
    (∀ i, i < n → a i < r i) → (∀ i, i < n → b i < r i) →
    value r a n = value r b n → ∀ i, i < n → a i = b i := by
  induction n with
  | zero =>
    intro _ _ _ i hi
    omega
  | succ n ih =>
    intro ha hb same i hi
    have step : (a n, value r a n) = (b n, value r b n) :=
      DigitEdgeCode.code_injective (r n) _ _ (ha n (Nat.lt_succ_self n))
        (hb n (Nat.lt_succ_self n)) same
    rcases Nat.lt_or_ge i n with small | large
    · exact ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
        (congrArg Prod.snd step) i small
    · have atTop : i = n := by omega
      subst i
      exact congrArg Prod.fst step

/-- Every constituent unsigned payload sum can be decoded when its
three-site bound fits under its corresponding guarded radix. -/
theorem triple_projection (r a b c x y z : Nat → Nat) (n : Nat)
    (left : ∀ i, i < n → a i + b i + c i < r i)
    (right : ∀ i, i < n → x i + y i + z i < r i)
    (same : value r a n + value r b n + value r c n =
      value r x n + value r y n + value r z n) :
    ∀ i, i < n → a i + b i + c i = x i + y i + z i := by
  apply equal_digits r _ _ n left right
  rw [sum_three r a b c, sum_three r x y z]
  exact same

end Erdos41.GuardedWindowDigits
#print axioms Erdos41.GuardedWindowDigits.equal_digits
#print axioms Erdos41.GuardedWindowDigits.triple_projection
