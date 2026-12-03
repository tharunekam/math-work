import Mathlib

/-! W08 complementary arithmetic helper draft. NOT compiled or official-checked.
The hypotheses are the geometry/counting obligations described in COLLISION_BUDGET.md;
these lemmas alone do not establish the Erdős 827 statement. -/
namespace W08

theorem collision_budget16 (E d A d22 d4 EX deficit : ℕ)
    (shadow : 389277 ≤ E + 25*d)
    (refined : 2*E + 4*A ≤ 279720 + EX + 16*d4)
    (collision : A = 2*d + 2*d22 + 10*d4)
    (cap : A + deficit ≤ 22644) :
    23310 + 21*deficit + 50*d22 + 234*d4 ≤ EX := by
  omega

theorem collision_budget12 (E d A d22 d4 EX deficit : ℕ)
    (shadow : 389277 ≤ E + 25*d)
    (refined : 2*E + 4*A ≤ 279720 + EX + 12*d4)
    (collision : A = 2*d + 2*d22 + 10*d4)
    (cap : A + deficit ≤ 22644) :
    23310 + 21*deficit + 50*d22 + 238*d4 ≤ EX := by
  omega

theorem one_dense_tradeoff (EX deficit d22 d4 : ℕ)
    (budget : 23310 + 21*deficit + 50*d22 + 238*d4 ≤ EX)
    (cap : EX ≤ 31968) :
    21*deficit + 50*d22 + 238*d4 ≤ 8658 ∧ d22 ≤ 173 ∧ d4 ≤ 36 := by
  omega

theorem fan_cycle_budget (E d A d22 d4 EX deficit I : ℕ)
    (shadow : 389277 ≤ E + 25*d)
    (refined : 2*E + 6*A ≤ 303030 + EX + 24*d4 + 4*I)
    (collision : A = 2*d + 2*d22 + 10*d4)
    (cap : A + deficit ≤ 22644) :
    45288 + 19*deficit + 50*d22 + 226*d4 ≤ EX + 4*I := by
  omega

theorem pending_weighted_tradeoff (d A d22 d4 E1 deficit : ℕ)
    (weighted : 778554 ≤ 46*d + E1)
    (fan : E1 + 18*deficit ≤ 803862)
    (collision : A = 2*d + 2*d22 + 10*d4)
    (cap : A + deficit ≤ 22644) :
    41*deficit + 46*d22 + 230*d4 ≤ 546120 := by
  omega

end W08
