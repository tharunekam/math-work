prelude
import lemmas.SunSieveGrid
import lemmas.SunGlobalOffsetInjection

namespace SunSieveWindows

/-- A surviving residual is explicitly a difference from an odd-odd Sun offset.
A logarithmic cutoff in the first exponent makes all pairs distinct across
all rows and columns. The injection gives at least 2·I·J such residuals. -/
theorem two_per_cell_injective {n A I J k : Nat}
    (hfit : 9^(A+42*I+1)+25^(9*J-1) < n)
    (hrow : k+1≤2*(A+2)) (hcol : 9*J≤3^k) :
    ∃ F : (Fin I × Fin J × Bool) → Nat,
      (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ Survives (F x) ∧
        ∃ b d : Nat, A+2 ≤ b ∧ b ≤ A+42*I+1 ∧ d<9*J ∧ n=F x+9^b+25^d :=
  count_of_injective_offsets hfit hrow hcol SunOffsetInjection.offset_injective

#print axioms two_per_cell_injective
end SunSieveWindows
