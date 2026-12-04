# Iterating the mod-17 prime cofactor conditions

The mod-17 theorem rules out one further combination of residue and
parity. Each of the other nine nonzero combinations admits arbitrarily
large endpoints that pass every prescribed finite set of prime-divisibility
tests on its nine required cofactors. The same endpoints can occupy a
nonzero residue modulo 29 at which the divisor-count argument used at 17
runs out of margin.

## One parity combination is impossible

Write `W=360360`, `n=Wt`. The existing fixed divisibility certificates
leave t even or `t=3 mod 8`. The five new triples `(r,k,a)` are
`(11,28,476)`, `(13,30,510)`, `(14,14,238)`, `(15,15,255)`, and
`(16,16,136)`. Given the size and shift-budget hypotheses, `n=r mod 17`
requires `q=(n−k)/a` to be prime and coprime to a. These implications are
formalized in `Mod17BranchPrime.lean` and independently reviewed in
`../runtime/MOD17_BRANCH_PRIME_REVIEW.md`.

If t is even, then 16 divides n. On residue 16, the equality
`n−16=136q=8*17*q` would give `2 | q`. Since 2 also divides 136, this
contradicts coprimality. Thus `n=16 mod 17` forces `t=3 mod 8` for any
good endpoint above the theorem's threshold.

## A residue modulo 29 where the same prime-forcing margin fails

For every positive shift k satisfying `k=17 mod 29` and **every divisor
d of k**, the following inequality holds:

\[
4\tau(29d)\le k+2.
\]

This is `W13Mod29Limit.four_card_adjoined_le_budget` in
`Mod29BranchLimit.lean`. Its source SHA-256 is
`2c11b15b35a0fa81a3210503f8e1e2270edfbca0c5400dfbf90f7dceca3d6206`,
and the strict compiler receipt SHA-256 is
`df57b71c3706eaf57b0d62a5c05ce933724207fd10636d5c040f34b79ea893cb`.
The check returned exit 0 with four standard axiom reports.

For an elementary proof, pairing a divisor with its complement gives
`tau(k) ≤ 2 floor(sqrt(k))`. Hence `8 tau(k) ≤ k` for `k≥256`.
The smaller shifts in the indicated class are 17, 46, 75, 104, 133, 162,
191, 220, and 249, with divisor counts 2, 4, 6, 8, 4, 10, 2, 12, and 4.
They all satisfy `8 tau(k)≤k+2`. Because `29` divides no such k, it
is coprime to every d dividing k. Thus `4 tau(29d)=8 tau(d)≤8 tau(k)`.
The Lean proof avoids real square roots by pairing at `B=floor(k/16)`
in the large range.

At an endpoint `n=17 mod 29`, a test using the new prime 29 and a wheel
base d dividing k can apply only when `k=17 mod 29`. This inequality
prevents a violation based on a composite quotient contributing three
divisors, or even four divisors after a separate nonsquare argument.
It applies to any choice of wheel with `d|k`.

One might also keep a previously known factor 17 when it divides the same
predecessor. On any of the five nonzero surviving mod-17 branches, this
still fails to give the four-divisor margin at the mod-29 residue above.
To see this, simultaneous divisibility requires `k=17 mod 29` and
`k=r mod 17`. For `k≥1024`, the same elementary bound gives
`16 tau(k)≤k`. For the smaller values `k=17+29j`, `0≤j≤34`, direct
divisor counting leaves only the following exceptions to
`16 tau(k)≤k+2`:

| k | tau(k) | k mod 17 |
| ---: | ---: | ---: |
| 17 | 2 | 0 |
| 46 | 4 | 12 |
| 75 | 6 | 7 |
| 104 | 8 | 2 |

None has residue 11, 13, 14, 15, or 16. On the simultaneous nonzero
branch the primes 17 and 29 are coprime to k. For every d dividing k,
`4 tau(17*29*d)=16 tau(d)≤k+2`. This two-prime extension is an elementary
finite calculation accompanying the one-prime Lean theorem. More
divisors forced by other information could produce a different argument.

## All nine compatible nonzero branches survive finite prime tests

Fix any row `(r,k,a)` above and a permitted parity class. Use an even t
for r in `{11,13,14,15}`, or use `t=3 mod 8` for any of the five r.
Let P be **any finite set of primes** and H **any lower bound**. We can
choose n=Wt>H so that all of the following hold simultaneously:

1. The selected parity condition holds, `n=r mod 17`, and `n=17 mod 29`.
2. The original eight cofactors and the row's ninth cofactor are positive
   integers greater than one. None has a prime factor in P.
3. The ninth cofactor is coprime to its fixed base a.
4. Every one of the thirteen uniform sieve shifts avoids every test prime
   in P that is larger than 13.

Choose t using the Chinese remainder theorem with these congruences:

- Set `t=0 mod 8` for the even choice, or `t=3 mod 8` for the odd choice.
- Set `Wt=k+17 mod 289`. This gives the desired residue r and exactly
  one factor of 17 in n−k.
- Set `Wt=17 mod 29`.
- Set `t=0 mod p` for every odd prime in `P ∪ {3,5,7,11,13}` other than
  17 or 29.

The moduli are pairwise coprime and W is invertible modulo both 289 and
29. Their common progression contains arbitrarily large positive t.

For an odd prime p other than 17 and 29 in the final condition, each
shift's odd part divides W. Thus `v_p(n)>v_p(k')` for each of the eight
old shifts k' and the selected ninth shift. In `n−k'`, the p-adic
valuation is exactly `v_p(k')`. Each prescribed denominator has this
same p-adic valuation, so the normalized cofactor is a unit modulo p.
At 17 none of the old eight shifts is congruent to r. The ninth numerator
is congruent to 17 modulo 289 and its denominator contains 17 exactly
once. At 29 none of the eight old shifts or the possible ninth shifts
is congruent to 17, and every denominator is a unit modulo 29.

For even t, every old denominator is its shift. The selected extra shift
then belongs to `{28,30,14,15}`, whose power of two is strictly smaller
than the one in n. All nine cofactors are odd. For odd t in the specified
class, `n/8=45045t=7 mod 8`. This gives `v_2(n−8)=4` and `v_2(n−24)=5`,
matching the exceptional denominators 16 and 96. The other old shifts
have smaller 2-adic valuation than n. The same holds at 28, 30, 14, 15.
At the exceptional ninth shift 16, `v_2(n−16)=3=v_2(136)`. This proves
the required oddness in every permitted branch. Including the prime
factors of a in the construction gives the claimed coprimality.

For the uniform sieve, primes larger than 13 other than 17 and 29 divide
n and divide none of the thirteen offsets, since each offset divides W.
The residues r at 17 are precisely surviving residues. At 29 the residue
17 is absent from the thirteen offsets. Thus every stipulated sieve test
also passes at this same positive endpoint.

These are common endpoints for *all* the tests in one finite list. The
conclusion is local admissibility of the nine forms. It provides no
primality assertion about their values. For residue zero at 17 an even
multiplier divisible by every prescribed prime and 17 already keeps
all eight old cofactors `n/k−1` nonzero modulo every test prime. This
zero construction can be repeated for arbitrarily many prescribed primes.
No fixed positive n can be divisible by every prime. The finite
construction has quantifiers `for every finite P and every H there
exists n>H`, which cannot be changed to `there exists n for all P`.

The resulting limitation concerns deductions from these specific prime
forms, local divisibility tests, and divisor-count margins. A proof of
the unrestricted root would require an argument that controls actual
cofactors across arbitrarily large endpoints or supplies a concrete good
endpoint and all its shift budgets.
