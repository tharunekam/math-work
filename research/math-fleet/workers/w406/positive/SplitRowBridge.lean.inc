
namespace MathFleet.W406.PositiveNative
open MathFleet.W406.PositiveNat

def rowPrices (b c D : Nat) (xs : List Nat) (p : Prices) : Bool := check isComp b c D xs p

def rowChildren (b c D : Nat) (xs : List Nat) (cutoff : Nat) : List Child := children isComp b c D xs cutoff

private theorem andTrue {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

private theorem decisionTrue {p : Prop} [d : Decidable p] (hp : p) : decide p = true := by
  cases d with
  | isFalse h => exact (h hp).elim
  | isTrue _ => rfl

theorem assemblePriced {level b c D : Nat} {xs : List Nat} {p : Prices} {expected : List Child}
    (levelPos : 0 < level) (prices : rowPrices b c D xs p = true)
    (edges : rowChildren b c D xs p.cutoff = expected) : pricedRow level b c D xs p expected = true :=
  andTrue (andTrue (decisionTrue levelPos) prices) (decisionTrue edges)

end MathFleet.W406.PositiveNative
