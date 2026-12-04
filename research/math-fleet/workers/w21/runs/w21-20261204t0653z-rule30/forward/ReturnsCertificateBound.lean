import FormalConjectures.Other.Rule30

/-!
# Arithmetic age limit of the existing three-return certificate

This proves a limitation of three hypotheses of
Rule30HorizontalDiversity.Returns.three_snapshots in sponsor PR 533 at
d710bc405f13f71947342bd827b9dd8111ed3a5d.

The source compares actual ages w+a, w+b and w+c. Its separation and
room hypotheses alone imply that the latest compared age is below 2*w.
No root nonperiodicity or vocabulary upper bound is asserted.
-/

namespace MathFleetW21Rule30

theorem three_snapshots_latest_age_bound_int (w a b c : ℤ)
    (separated : a < b)
    (late : 2 * b ≤ c)
    (room : 2 * (c - a) ≤ w + 1) :
    w + c + 1 ≤ 2 * w := by
  omega

end MathFleetW21Rule30

