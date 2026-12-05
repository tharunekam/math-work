import SearchApplication
import Remainder

namespace OMA.W95.SimplePart

theorem root_model (C : OMA.W95.SimplePart 167772161) :
    Phantom167.Model (State C) :=
  complete_model C (remainder_bound C)

theorem h3_of_root (cert : Phantom167.Cert)
    (hcert : Phantom167.check cert [] 1 1 3 = true) :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 167772161) →
      padicValNat 2 (padicValNat 2 n) = 23 → False :=
  no_exceptional167 (fun C => remainder_bound C) cert hcert

#print axioms root_model
#print axioms h3_of_root
end OMA.W95.SimplePart
