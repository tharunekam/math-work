module
prelude
public import SunBelowDistanceUpper
public import SunExtremeAboveGap
public import SunGlobalFactorialRelation
public import SunExtremePrimeResidues

@[expose] public section
namespace SunA154258.BelowDistance
open FiniteUpper GlobalMenuTrial FactorialRelation

private theorem below_prime : PrimeSquareGap.Prime 3887434512859 := by
  apply BatchTrial.prime_of_product (P:=3887434512859) (limit:=2097154) (Nat.dvd_refl _) (by decide) (by decide)
  exact CertifiedMenuRow.excluded_from_inverse _ 1937942228539 numberFactorial 21
    factorial_value inverse_below

private theorem above_prime : PrimeSquareGap.Prime 3889269173497 := by
  apply BatchTrial.prime_of_product (P:=3889269173497) (limit:=2097154) (Nat.dvd_refl _) (by decide) (by decide)
  exact CertifiedMenuRow.excluded_from_inverse _ 3642909325362 numberFactorial 21
    factorial_value inverse_above

def EligibleResidual (p : Nat) : Prop :=
  PrimeSquareGap.Prime p ∧ p%2=1 ∧ ∃ i j, 1<i ∧ 1<j ∧
    (value i%2=1 ∨ value j%2=1) ∧ p+value i+(value j)^2=3889271798931

theorem two_extrema :
    EligibleResidual 3887434512859 ∧ EligibleResidual 3889269173497 ∧
    (∀ p, EligibleResidual p → p<1972123^2 → p≤3887434512859) ∧
    (∀ p, EligibleResidual p → 1972123^2<p → 3889269173497≤p) := by
  refine ⟨⟨below_prime,by decide,46,16,by decide,by decide,by decide +kernel,by decide +kernel⟩,
    ⟨above_prime,by decide,25,17,by decide,by decide,by decide +kernel,by decide +kernel⟩,?_,?_⟩
  · rintro p ⟨prime,odd,i,j,hi,hj,par,sum⟩ below
    exact below_upper p i j hi hj odd prime par sum below
  · rintro p ⟨_,_,i,j,hi,hj,par,sum⟩ above
    exact above_lower p i j hi hj par sum above

#print axioms two_extrema
end SunA154258.BelowDistance
