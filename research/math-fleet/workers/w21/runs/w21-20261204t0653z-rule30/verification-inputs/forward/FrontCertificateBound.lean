import FormalConjectures.Other.Rule30

/-!
# Arithmetic age limit of the existing finite-front certificate

This proves only a limitation of the hypotheses of
Rule30HorizontalDiversity.Lower.first_visit in sponsor PR 533 at
d710bc405f13f71947342bd827b9dd8111ed3a5d.
It does not prove or refute center-column nonperiodicity.

Here t is the base age, h the transported increment, w the western
window radius, rho the optional lag, and q the initial marked position.
The support hypothesis follows from the actual finite seed; visibility
and margin are explicit hypotheses of that first-visit certificate.
-/

namespace MathFleetW21Rule30

theorem front_certificate_age_bound_int (t h w rho q : ℤ)
    (support : -(t + rho) ≤ q)
    (visibility : -w + rho ≤ q + h)
    (margin : q + h + 2 * (t + rho + (q + h)) ≤ -rho) :
    t + h + 4 * rho ≤ 2 * w := by
  omega

end MathFleetW21Rule30
