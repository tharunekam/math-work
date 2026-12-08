prelude
import lemmas.SunParitySieveCount
import lemmas.SunParitySieveEveryColumn

namespace SunParitySieve
open SunSieveWindows

theorem parity_twenty_seven_square {n t : Nat} (hc : n%4≠0) (h3 : n%3≠1)
    (h : 8*9^(43*t+1)<n) :
    ∃ a c : Nat, a≤1 ∧ c≤1 ∧
      ∃ F : (Fin t × Fin (27*t)) → Nat,
        (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ (F x)%4=1 ∧ Survives (F x) ∧
          ∃ b : Nat, t+2≤b ∧ b≤43*t+1 ∧
            n=F x+4^a*9^b+4^c*25^x.2.val :=
  parity_many_of_injective scaled_injective hc h3 h

end SunParitySieve
