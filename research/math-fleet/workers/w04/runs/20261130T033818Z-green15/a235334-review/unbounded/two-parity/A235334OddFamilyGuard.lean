import A235334OddFamily

#check (_root_.A235334Review.oddCofactorRatiosUnbounded :
  ∀ M : ℕ, ∃ d e : ℕ, 3 ≤ d ∧ Odd d ∧ 0 < e ∧ Odd e ∧ e^4 < 2*d^2 ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p=2 ∨ p%4=3) ∧
    M*d^2 < (2*d*e)^2+1)
#print axioms _root_.A235334Review.oddCofactorRatiosUnbounded

#check (_root_.A235334Review.largerPrimeOfOddUnboundedFamily :
  ∀ d e : ℕ, 3 ≤ d → Odd d → 0 < e → Odd e → e^4 < 2*d^2 →
    (∀ p : ℕ, p.Prime → p ∣ d → p=2 ∨ p%4=3) →
    let D := d^2
    let k := (2*d*e)^2+1
    let u := D*k
    (2*u^2-1).Prime →
    (∀ a b : ℕ, 0<a → 0<b → a*b=(2*u^2-1)*(2*u^2+1) → IsSquare (a+b)) →
    (2*u^2+1).Prime)
#print axioms _root_.A235334Review.largerPrimeOfOddUnboundedFamily
