import Mathlib

namespace FleetHelpers.TightMarkedCards

theorem old_excess {q oldTotal S : ℤ}
    (hgeom : oldTotal = 3*481 - (481-q+14))
    (hbase : oldTotal = 14*79+2*82+S) :
    S = q - 322 := by omega

theorem tight_row {q S ordinary slack total tight : ℤ}
    (eqS : S = q-322) (regular : 61 + slack ≤ ordinary)
    (row : total = ordinary+78-S)
    (cap : total ≤ 13*8+2*9+tight) :
    17-S+slack ≤ tight := by omega

theorem union_bound {R d sum e between : ℤ}
    (rowLower : R*d ≤ sum) (localDouble : sum ≤ e+between) :
    R*d-between ≤ e := by omega

theorem three_cases {q S edges : ℤ} (hq : q=332 ∨ q=333 ∨ q=334)
    (s : S=q-322)
    (certificate : (14-S)*(17-S) - ((14-S)*(13-S))/2 ≤ edges) :
    (q=332 → 22≤edges) ∧ (q=333 → 15≤edges) ∧ (q=334 → 9≤edges) := by
  rcases hq with h | h | h <;> subst q <;> norm_num at s <;> subst S <;> norm_num at *

theorem old_fourteen_count {q mu_i mu_j ei ej di dj oldPair rootColour card : ℤ}
    (hi : mu_i=61+ei+di) (hj : mu_j=61+ej+dj)
    (hpair : oldPair+rootColour=9+ei+ej) (count : card=q-mu_i-mu_j+oldPair) :
    card=q-113-di-dj-rootColour := by omega

end FleetHelpers.TightMarkedCards
