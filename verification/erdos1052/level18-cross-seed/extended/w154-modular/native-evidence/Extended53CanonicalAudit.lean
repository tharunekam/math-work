module
prelude
public import Init
public import Extended53CanonicalExclusions

@[expose] public section

example {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ Extended53.forbidden, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := Extended53.exclusions h uniq

#print axioms Extended53.exclusions
