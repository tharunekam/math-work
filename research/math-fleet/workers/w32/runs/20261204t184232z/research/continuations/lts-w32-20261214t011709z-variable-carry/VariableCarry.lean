import Mathlib

namespace W32VariableCarry

/-- Every choice of the final three signed digits determines exactly one first digit. -/
def signedFiberEquiv {G : Type*} [AddCommGroup G] (r : G) :
    {t : G × G × G × G // t.1 - t.2.1 - t.2.2.1 + t.2.2.2 = r} ≃ G × G × G where
  toFun t := t.1.2
  invFun t := ⟨(r + t.1 + t.2.1 - t.2.2, t), by
    change r + t.1 + t.2.1 - t.2.2 - t.1 - t.2.1 + t.2.2 = r
    abel⟩
  left_inv := by
    rintro ⟨⟨a,b,c,d⟩,h⟩
    apply Subtype.ext
    change (r + b + c - d,b,c,d) = (a,b,c,d)
    have ha : r + b + c - d = a := by
      rw [← h]
      abel
    rw [ha]
  right_inv := by intro t; rfl

theorem signedFiberCard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r : G) :
    Fintype.card {t : G × G × G × G // t.1 - t.2.1 - t.2.2.1 + t.2.2.2 = r} =
      Fintype.card G ^ 3 := by
  simpa [Fintype.card_prod, pow_succ, mul_assoc] using
    Fintype.card_congr (signedFiberEquiv r)

theorem signedSquare (a b c d : ℝ) :
    (a-b-c+d)^2 = a^2+b^2+c^2+d^2 - 2*a*b - 2*a*c + 2*a*d +
      2*b*c - 2*b*d - 2*c*d := by ring

theorem signedCubicSwap (a b c d : ℝ) :
    (a-b-c+d)^3 + (b-a-d+c)^3 = 0 := by ring

theorem carryTelescopingStep (x y g h w v : ℂ) (hw : w*g = v*h) :
    w * (h*x-g*y) + v*h*y = w*h*x := by
  calc
    w * (h*x-g*y) + v*h*y = w*h*x - (w*g)*y + (v*h)*y := by ring
    _ = w*h*x := by rw [hw]; ring

end W32VariableCarry
