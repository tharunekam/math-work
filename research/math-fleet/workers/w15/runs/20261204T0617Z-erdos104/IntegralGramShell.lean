import Init

/-! Binary Gram forms and the integral shell constraints for equal-radius circles. -/
open Lean.Grind
universe u

namespace IntegralGramShell

def quad {R : Type u} [CommRing R] (a b c x y : R) : R :=
  a * x ^ 2 + 2 * b * x * y + c * y ^ 2

def mixed {R : Type u} [CommRing R] (a b c x y z w : R) : R :=
  a * x * z + b * (x * w + y * z) + c * y * w

def delta {R : Type u} [CommRing R] (a b c : R) : R := a * c - b ^ 2

def wedge {R : Type u} [CommRing R] (x y z w : R) : R := x * w - y * z

theorem gramDeterminant {R : Type u} [CommRing R] (a b c x y z w : R) :
    quad a b c x y * quad a b c z w - (mixed a b c x y z w) ^ 2 =
      delta a b c * (wedge x y z w) ^ 2 := by
  unfold quad mixed delta wedge
  grind

theorem equalRadiusChord {R : Type u} [CommRing R] (a b c x y z w : R)
    (h : quad a b c (z - x) (w - y) = quad a b c z w) :
    quad a b c x y = 2 * mixed a b c x y z w := by
  unfold quad mixed at *
  grind

theorem centerShell {R : Type u} [CommRing R] (a b c x y z w : R)
    (h : quad a b c (z - x) (w - y) = quad a b c z w) :
    4 * quad a b c z w * quad a b c x y - (quad a b c x y) ^ 2 =
      4 * delta a b c * (wedge x y z w) ^ 2 := by
  have hs := congrArg (fun t : R => t ^ 2) (equalRadiusChord a b c x y z w h)
  calc
    _ = 4 * (quad a b c x y * quad a b c z w - (mixed a b c x y z w) ^ 2) := by
      rw [hs]
      grind
    _ = _ := by rw [gramDeterminant]; grind

theorem normalizedShell {R : Type u} [CommRing R] (a b c x y z w A B : R)
    (h : quad a b c (z - x) (w - y) = quad a b c z w)
    (hr : B * quad a b c z w = A) :
    (2 * A - B * quad a b c x y) ^ 2 + 4 * delta a b c * (B * wedge x y z w) ^ 2 =
      4 * A ^ 2 := by
  calc
    _ = 4 * A ^ 2 - B ^ 2 *
          (4 * quad a b c z w * quad a b c x y - (quad a b c x y) ^ 2) +
          4 * delta a b c * (B * wedge x y z w) ^ 2 := by
      rw [← hr]
      grind
    _ = _ := by rw [centerShell a b c x y z w h]; grind

theorem discriminantShell {R : Type u} [CommRing R] (a b c x y z w A B d k : R)
    (h : quad a b c (z - x) (w - y) = quad a b c z w)
    (hr : B * quad a b c z w = A) (hd : delta a b c = d * k ^ 2) :
    (2 * A - B * quad a b c x y) ^ 2 + d * (2 * B * k * wedge x y z w) ^ 2 =
      4 * A ^ 2 := by
  calc
    _ = (2 * A - B * quad a b c x y) ^ 2 + 4 * delta a b c * (B * wedge x y z w) ^ 2 := by
      rw [hd]
      grind
    _ = _ := normalizedShell a b c x y z w A B h hr

theorem displacementNorm {R : Type u} [CommRing R] (a b c x y : R) :
    a * quad a b c x y = (a * x + b * y) ^ 2 + delta a b c * y ^ 2 := by
  unfold quad delta
  grind

end IntegralGramShell

#print axioms IntegralGramShell.gramDeterminant
#print axioms IntegralGramShell.equalRadiusChord
#print axioms IntegralGramShell.centerShell
#print axioms IntegralGramShell.normalizedShell
#print axioms IntegralGramShell.discriminantShell
#print axioms IntegralGramShell.displacementNorm
