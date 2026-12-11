# Donor odd exponents: proposed continuation

Session: `sess-20261211-2244-a0bd`.

**Status: mathematical proposal only; unformalized and unclaimed future scope.**
This note makes no registered completion claim. The proposed continuation
depends on accepted replay of the current multiplicity lemma. Do not start it
without a fresh ownership check and claim.

## Proposed exact normal form

Retain precisely the current hypotheses: natural `a,q,j,b`, a finite set `S`,
`Odd a`, prime `q`, `q ≠ 3`, every member of `S` prime, and

```lean
(2 ^ a + 1) * (∏ s ∈ S, (1 + s)) =
  2 ^ b * q ^ j * (∏ s ∈ S, s)
```

For `d := orderOf (2 : ZMod q) / 2`, propose the conclusion:

```lean
(∀ r : ℕ, r ∣ a → r % 6 = 1) ∨
  (d.Prime ∧ d % 6 = 5 ∧ orderOf (2 : ZMod q) = 2 * d ∧
    ∃ m : ℕ, Odd m ∧ a = d * m ∧ ¬ d ∣ m ∧
      ∀ r : ℕ, r ∣ m → r % 6 = 1)
```

There is no new assumption that `q` belongs to a finite list, no bound on
`S.card`, and no assumption excluding the donor case. In the second arm the
exceptional prime factor is determined by `q`, rather than merely unique
among the prime factors of one exponent.

## Proof outline and reusable sources

1. If some divisor of `a` is not 1 modulo 6, the proved divisor dichotomy
   makes it 5 modulo 6. The elementary `prime_two_mod_three` helper supplies
   a prime divisor `p` that is 2 modulo 3; oddness makes `p % 6 = 5`.
2. The divisor dichotomy gives `q ∣ 2^p+1`. In `ZMod q`, therefore,
   `2^p = -1`; `q ≠ 2` follows since this binary sum is odd.
   The order of 2 divides `2*p` and does not divide `p`.
   Since `p` is prime, the only possibilities are 2 and `2*p`.
   Order 2 would give `q ∣ 3`, contradicting prime `q ≠ 3`.
   Hence `orderOf (2 : ZMod q) = 2*p`, so `d=p`.
3. Write `a=p*m`. The multiplicity lemma `¬p^2 ∣ a` gives `¬p ∣ m`.
4. If a divisor `r` of `m` were 5 modulo 6, the divisor dichotomy would
   give `q ∣ 2^r+1`. Since `p ∤ m`, prime `p` is coprime to `r`.
   `DonorPrimeUniquenessA0bd.common_divisor_dvd_three` then gives `q ∣ 3`,
   a contradiction. Thus every divisor of `m` is 1 modulo 6.

This uses `DonorDivisorA0bd`, `DonorPrimeUniquenessA0bd`,
`DonorMultiplicityA0bd`, and the attributed prime-factor helper in
`OddPowerQuotientA0bd`. Original balance credit remains with session 5f75;
the prime-factor helper remains credited to 6070. The canonical R4 order
lemmas are private, so any copied argument must retain its original credit.

## Actual registered boundary

The canonical declaration is
`OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4.H2`, in
`reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean`.
The inspected upstream commit is `53bf711a4b57effd9b55e65033a669350c8a3fb5`,
with source blob `f7e1afa1db209db34aa8dbc480226de513d3d223`.
It quantifies over arbitrary prime `q ≠ 2`, fixed `k,k₀,j,T`, and asks for
finiteness of all admissible binary exponents. It retains the case `q=3`
and both exponent parities. It has no restriction to `{23,41,53,97}`.

The existing catalogue reduction
`Erdos1052.erdos_1052.R2.H2.R1.H2.R4.H2.R1` preserves those filters and
replaces the residual-support witness by its finite recursive search.
Its remaining H2 still asks for finiteness of the exponents passing that
search. Neither exact boundary is closed by the proposed normal form.

For an odd exponent in the original H2 set with `q ≠ 3`, extract its
witness `S'` and use `b=a+1-k₀`; its prime-membership and balance fields
instantiate the helpers directly. The original order argument also gives
`d ∣ a`. Consequently, if this fixed half-order has a prime factor that is
5 modulo 6 but is not itself that prime, the entire odd-exponent arm is
empty. This is a uniform arithmetic filter on arbitrary `q`, not a new
registered target.

## Remaining obstruction and false strengthenings

The surviving cofactor may contain arbitrarily large primes 1 modulo 6,
and arbitrarily high powers of those primes. The normal form supplies no
upper bound on that cofactor or on the residual support cardinality.
The existing bounded-cardinality result already proves finiteness when
`S'.card ≤ M` for fixed `M`; it explicitly leaves the possibility of
unbounded support. See `verification/erdos1052/residual-cardinality/README.md`.
The registered bound `S'.card ≤ a+1-k₀` does not supply a fixed `M`.

Two actual inner-balance witnesses rule out naive stronger conclusions:

- `a=5, q=11, j=1, b=2, S={3}` gives `33*4 = 4*11*3`.
  Thus one cannot assert that all divisors of every donor exponent are
  1 modulo 6, or that the exceptional prime never occurs.
- `a=7, q=43, j=1, b=2, S={3}` gives `129*4 = 4*43*3`.
  Thus one cannot require every donor exponent to have a prime factor
  5 modulo 6. These are inner-balance witnesses, not witnesses of all
  the outer registered filters.

Even for fixed `q=11`, the integers `a=5*7^e` satisfy the proposed
prime-factor shape, its multiplicity restriction, and `11 ∣ 2^a+1` for
every natural `e`. This only exhibits the insufficiency of those necessary
conditions: it does not assert that these integers admit a residual
balance or satisfy the full registered filters.

A genuine finiteness proof still needs a uniform restriction on the
remaining cofactor or on support growth, coupled to the exact Euler
balance and outer closure/valuation budget. Repeating bounded numerical
sieves or the already proved bounded-cardinality argument does not fill
that gap. The separate even-exponent and `q=3` arms also remain.
