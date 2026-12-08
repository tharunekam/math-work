prelude
import Init.NotationExtra
import Init.RCases
import A239207TailConditional
import A239207TailCertifiedWindow

namespace A239207Tail.Join
open A239207Tail PartitionPrimeCertificate

/-- All sixteen prime certificates are discharged. The two inputs identify
the two coefficient products with the intended partition count functions. -/
theorem first_sixteen_of_coefficients (p q : Nat → Nat)
    (ordinary : ∀ n, n ≤ 1016 → p n = digit 1017 (computedP 1017 1016) n)
    (distinct : ∀ n, n ≤ 1016 → q n = digit 1017 (computedQ 1017 1016) n)
    (n : Nat) (lo : 1001 ≤ n) (hi : n ≤ 1016) :
    ∃ k : Nat, 0 < k ∧ k ≤ n ∧ ByDivisors (k*p n*q n*(p n-q n)-1) := by
  obtain ⟨hp, hq⟩ := counts_from_coefficients p q ordinary distinct n lo hi
  rw [hp, hq]
  exact certified_window n lo hi

/-- The interval is unconditional for the coefficient products built by
the certified ordinary and distinct partition recurrences. -/
theorem first_sixteen_computed (n : Nat) (lo : 1001 ≤ n) (hi : n ≤ 1016) :
    let p := digit 1017 (computedP 1017 1016) n
    let q := digit 1017 (computedQ 1017 1016) n
    ∃ k : Nat, 0 < k ∧ k ≤ n ∧ ByDivisors (k*p*q*(p-q)-1) :=
  first_sixteen_of_coefficients
    (digit 1017 (computedP 1017 1016)) (digit 1017 (computedQ 1017 1016))
    (fun _ _ => rfl) (fun _ _ => rfl) n lo hi

end A239207Tail.Join

#print axioms A239207Tail.Join.first_sixteen_of_coefficients
#print axioms A239207Tail.Join.first_sixteen_computed
