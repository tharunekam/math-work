# Exact structural consequences of unitary perfection

## Verified conclusions

The standalone `UnitaryStructure.lean` uses the exact upstream `Erdos1052.IsUnitaryPerfect` definition and proves:

- Every unitary perfect number is even, independently of the unfinished upstream evenness theorem.
- Its binary exponent `a = n.factorization 2` is strictly positive.
- With `S = n.primeFactors.erase 2`, the exact decomposition is `n = 2^a * ∏ p∈S, p^(n.factorization p)`.
- The quotient `n / 2^a` equals that odd-prime-power product, is positive, and is odd.
- The exact rational balance is `(1 + 1/2^a) * ∏ p∈S, (1 + 1/p^(n.factorization p)) = 2`.
- There exists `p ∈ n.primeFactors` such that `Odd p` and `n.factorization p = 1`.

The final declaration is:

```lean
theorem Erdos1052.W36.exists_odd_prime_factorization_eq_one
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ p ∈ n.primeFactors, Odd p ∧ n.factorization p = 1
```

Membership in `n.primeFactors` supplies primality; no additional hypothesis on `n` has been introduced.

## Exact connection to the abundance bound

The natural-number successor-product equality is cast to rational numbers and divided by the exact product of prime-power components. Every denominator is nonzero: `n>0` comes from unitary perfection, and every prime base is positive. `Finset.mul_prod_erase` removes exactly the binary factor, leaving every odd prime factor in the residual product.

For every prime in `S`, the bridge establishes oddness, a lower bound of three, and a positive factorization exponent. These satisfy all hypotheses of the already verified `MathFleet.W36.Abundance.exists_simple_component_of_rational_balance`. If every odd exponent were at least two, the odd part would have abundance strictly below `4/3`; the positive binary factor has abundance at most `3/2`, contradicting total abundance two. Thus an odd exponent equals one.

## Evenness and the small cases

The independent evenness argument uses the complete component finset. Its cardinality must be at least two: an empty set gives the impossible equality `1=2`; a singleton `{q}` gives `q+1=2q`, forcing `q=1` despite every complete component exceeding one. The file separately proves `not_isUnitaryPerfect_one`.

For odd `n`, every component is odd. The successor-product equality then gives `2^r ∣ 2n`, where `r` is the component count. Coprimality with odd `n` implies `2^r ∣ 2`, so `r≤1`, a contradiction. Therefore `n` is even, and its binary exponent is positive.

## Verification

Source SHA256: `fbddc83e0681258b0073bcaf7cd8efeef2c2a2d5c29f2c32b696a7fc9c7e6301`. Source length: 644 lines, 28240 bytes.

Exact command and complete output are in `UnitaryStructure.receipt.json`. The exact pinned upstream import compiled with exit status **0**, no warnings, and no errors. All 30 axiom reports lie within `[propext, Classical.choice, Quot.sound]`. The scan outside comments found zero `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide` tokens.

The incorporated `RepeatedPartAbundance.lean` source remains unchanged, with SHA256 `a06656302c3f07f8cb82ab2d9554749a8a1a9bcc42fdb02184da80dabed69b45`. The frozen divisor and finiteness files were not modified.

These are verified structural consequences. The full Erdős 1052 finiteness theorem remains unresolved; neither a root acceptance receipt nor publication-ready status is claimed.
