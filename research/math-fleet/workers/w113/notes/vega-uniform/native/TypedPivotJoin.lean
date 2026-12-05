prelude
import Init.Data.Fin.Lemmas

namespace VegaRayPolicies.PivotCases

theorem every_index (P : Nat → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    : ∀ p : Fin 13, P p.val :=
  (@Fin.cases 12 (fun j : Fin 13 => P (Nat.add j.val 0)) h0
    (@Fin.cases 11 (fun j : Fin 12 => P (Nat.add j.val 1)) h1
    (@Fin.cases 10 (fun j : Fin 11 => P (Nat.add j.val 2)) h2
    (@Fin.cases 9 (fun j : Fin 10 => P (Nat.add j.val 3)) h3
    (@Fin.cases 8 (fun j : Fin 9 => P (Nat.add j.val 4)) h4
    (@Fin.cases 7 (fun j : Fin 8 => P (Nat.add j.val 5)) h5
    (@Fin.cases 6 (fun j : Fin 7 => P (Nat.add j.val 6)) h6
    (@Fin.cases 5 (fun j : Fin 6 => P (Nat.add j.val 7)) h7
    (@Fin.cases 4 (fun j : Fin 5 => P (Nat.add j.val 8)) h8
    (@Fin.cases 3 (fun j : Fin 4 => P (Nat.add j.val 9)) h9
    (@Fin.cases 2 (fun j : Fin 3 => P (Nat.add j.val 10)) h10
    (@Fin.cases 1 (fun j : Fin 2 => P (Nat.add j.val 11)) h11
    (@Fin.cases 0 (fun j : Fin 1 => P (Nat.add j.val 12)) h12
    (fun q : Fin 0 => q.elim0))))))))))))))

end VegaRayPolicies.PivotCases
#print axioms VegaRayPolicies.PivotCases.every_index
