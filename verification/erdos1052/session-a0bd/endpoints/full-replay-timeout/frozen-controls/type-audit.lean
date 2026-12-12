import UnitaryNextSeedBounds

/-! Independent expected-type and axiom audit for the original session-2237
unitary endpoint applications. Session: sess-20261211-2244-a0bd.
Original source blobs:
UnitaryEndpointExclusions: c64f03213d630077b7fa1717b99c9f184797b401
UnitaryNextSeedBounds: 080e60908204a687ef815711b2ddeb56bde46d34
Every expected type below retains the actual Erdos1052.IsUnitaryPerfect
predicate, the full unique-53 biconditional, and all original hypotheses.
-/

#check (UnitaryEndpointExclusions.endpoint18_absent :
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    ¬ 210817253377 ∣ n)

#check (UnitaryEndpointExclusions.endpoint24_absent :
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    ¬ 3453757685761 ∣ n)

#check (UnitaryEndpointExclusions.excluded18 :
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 % (2 * (2 ^ 18 * 201051)) ≠ 2 ^ 18 * 201051)

#check (UnitaryEndpointExclusions.excluded24 :
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 % (2 * (2 ^ 24 * 17155)) ≠ 2 ^ 24 * 17155)

#check (UnitaryEndpointExclusions.multiplier18 :
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    ∀ {t : ℕ}, Odd t → n.factorization 53 = 2 ^ 18 * t →
    ¬ 201051 ∣ t)

#check (UnitaryEndpointExclusions.multiplier24 :
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    ∀ {t : ℕ}, Odd t → n.factorization 53 = 2 ^ 24 * t →
    ¬ 17155 ∣ t)

#check (UnitaryNextSeedBounds.lower18 :
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    ∀ {t q : ℕ}, n.factorization 53 = 2 ^ 18 * t → Odd t →
    q.Prime → q % (3 * 2 ^ (18 + 2)) = 1 → 53 ^ 2 ∣ q + 1 →
    q ∣ 53 ^ (2 ^ 18 * t) + 1 → 308017102849 ≤ q)

#check (UnitaryNextSeedBounds.lower24 :
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    ∀ {t q : ℕ}, n.factorization 53 = 2 ^ 24 * t → Odd t →
    q.Prime → q % (3 * 2 ^ (24 + 2)) = 1 → 53 ^ 2 ∣ q + 1 →
    q ∣ 53 ^ (2 ^ 24 * t) + 1 → 49261395836929 ≤ q)

#print axioms UnitaryEndpointExclusions.endpoint18_absent
#print axioms UnitaryEndpointExclusions.endpoint24_absent
#print axioms UnitaryEndpointExclusions.excluded18
#print axioms UnitaryEndpointExclusions.excluded24
#print axioms UnitaryEndpointExclusions.multiplier18
#print axioms UnitaryEndpointExclusions.multiplier24
#print axioms UnitaryNextSeedBounds.lower18
#print axioms UnitaryNextSeedBounds.lower24
