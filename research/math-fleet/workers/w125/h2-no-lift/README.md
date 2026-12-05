# Exact period of an H2 endpoint

For any nonconstant rational upper endpoint from R1.H2 of OEIS A087597, the primitive upper period is exactly

    ord_(v²)(10) = ord_rad(v)(10) = lcm { ord_p(10) : p divides v }.

Here `v` is the minimal common denominator of the two rational square roots and `rad(v)` is the product of its distinct prime factors. Thus passing from the square-free modulus to the full modulus does not increase the order of 10. This also gives a stronger finite frontier at the first possible largest prime `P=56,598,313`. There are 252 patterns satisfying the prime-valuation restriction, before testing the two words. Direct enumeration eliminates the pure pattern and the first mixed pattern, leaving 250 arithmetic patterns with this largest prime. Other largest primes remain possible. The original infinitude problem remains open.

## From a phase grid to a fixed digit index

Use the [preceding phase-grid theorem](../h2-orbits/README.md). For each prime power `p^a∥v` write `v²=p^(2a)M`, `t=v_p(10^(p−1)−1)`, and `k=v_p(ord_M(10))`, with order 1 at modulus 1. Put `N=p^max(0,2a−t−k)`. All `N` multipliers `1+jv²/N` are powers of 10 modulo `v²`. If `N>1`, the earlier argument showed that the input numerator is a `p`-unit, the input grid has exactly `N` points, and the only possible grid-output sizes are

    (N, output grid size) = (3,1) or (9,1).

In particular the paired output tails at all these input points are identical. The same assertion holds after any number of ordinary decimal shifts. A constant output of nines can be read in its all-nines expansion throughout. Use the usual nonterminating purely periodic expansion of the nonconstant input.

Let `x` be any input phase and `y={Nx}` its fractional part after scaling. The sorted input grid is exactly the set of fractions `(j+y)/N`, `0≤j<N`. Let `d,f` be the first two ordinary decimal digits of `y`. For a phase at grid index `j` the first digit is `A=floor((10j+d)/N)`. At the next ordinary phase the sorted index is `j'=(10j+d) mod N`; the new base tail is `{10y}`. The following digit is `B=floor((10j'+f)/N)`. Since all grid points have identical paired output tails, `|A−B|` is independent of `j`.

The following finite digit implication holds at each phase.

| Grid size | Possible second digit f when every index has the same edge difference |
|---:|:---|
| 3 | 0, 3, 6, 9 |
| 9 | 0, 9 |

The implication compares ten possibilities for each of `d,f` and three or nine possibilities for `j`. The Lean file [GridRotation.lean](GridRotation.lean) states this implication directly for each grid size and proves the two corresponding index-invariance identities. Its parameterized theorem `fixedTail` lifts these identities to an arbitrary sequence of grid indices by induction. Consequently all digits of the periodic base tail are divisible by `N`: apply the implication one phase earlier to obtain the current digit. The base tail is periodic because its denominator is coprime to 10. If it is zero, use its zero expansion.

Now `10≡1 mod N` for both `N=3` and `N=9`. Thus `j'=(10j+d) mod N=j` at *every* ordinary phase. Every power of 10 must preserve this sorted index. In contrast, the explicit phase-grid multipliers send one input phase to all `N` sorted indices. Since `N>1`, this is impossible. Therefore **N=1 at every prime divisor**, including 3, or equivalently

    2a ≤ v_p(10^(p−1)−1) + v_p(ord_M(10)).

## Exact order and primitive period

For an odd prime `p∤10`, the order modulo `p^(2a)` is the order modulo `p` multiplied by `p^max(0,2a−t)`. Indeed `ord_p(10)` divides `p−1` by a factor prime to `p`, so its first lifting valuation is also `t`; apply the usual lifting formula. The new inequality gives `max(0,2a−t)≤k`. The `p`-part of the order modulo `M` already occurs among the orders modulo the distinct primes dividing `M`: for each such prime `q≠p` the order modulo `q^b` differs from the order modulo `q` by a power of `q` alone. Thus no prime power is added to the least common multiple of prime orders by passing from `rad(v)` to `v²`.

Write the fractional endpoints as `r/v²,e/v²`. By minimality, for each prime dividing `v` at least one numerator is a unit. The least common multiple of the two reduced fractional denominators is therefore `v²`. For a nonconstant purely periodic decimal with reduced denominator `d`, its primitive period equals `ord_d(10)`. A constant decimal has period 1; its denominator divides 9, including 1 for zero or all nines, in agreement with the same order convention. The cyclic difference word repeats after any complete period of the input, so its period divides the primitive input period. Taking the least common multiple of both periods now gives exactly the primitive input period, and its value is `ord_(v²)(10)`.

## First possible largest prime

The [preceding calculation](../h2-orbits/README.md) gives `P=56,598,313` as a lower bound for the largest prime dividing `v`. When that largest prime is `P`, all smaller prime divisors lie in `{3,7,11,13,23,31,127,487,599}`. Each exponent above 3 is at most 1. At 3 there is maximum available `k=5` when 487 occurs, and at most 1 otherwise. Since `t=2`, the new inequality gives exponent at most 3 with 487 and at most 1 without it. The [pattern enumerator](mixed-patterns.mjs) returns 84, 84, 42, 42 patterns with respective exponents 0, 1, 2, 3. Their total is 252, including `P` itself. In every one of these patterns the primitive upper period is a multiple of 56,598,312.

The earlier paper excluded the pure denominator `P`. The first mixed candidate `3P` is excluded by the two-direction verification below. The candidate `9P` already violates the new valuation theorem, independently confirmed by the same finite search. Among the remaining 250 patterns with largest prime `P`, the smallest is `31P`. A segmented sieve through `9P=509384817` finds precisely 3, 487 and `P` among the 26,823,722 primes satisfying the search range, when tested for the base-ten Wieferich congruence. Combined with the earlier exclusion of largest prime at most 487, this implies **v>509384817** for every H2 endpoint, irrespective of its largest prime.

## Verification of the first mixed cases

For `v=sP` with `s=3` or `9`, put `A=s²` and `m=AP²`. If an input numerator is a multiple of `P`, it is a multiple of `P²` by the square condition. Its reduced denominator divides 9 or 81, hence its primitive period divides 9. This was excluded by the width-100 certificate. For a unit numerator, rotate to `r≡1 mod P`; this is possible because 10 generates the units modulo `P`. Euler's criterion gives `(2/P)=1` and `(5/P)=−1`, so the square scale at the normalized phase must be 2. Thus `r mod A` belongs to the class `2z² mod A`. Rotation by `10^(P−1)` fixes the full `P²` coordinate and permutes these smaller residues. The multiplier is 1 modulo 9 or 28 modulo 81. This leaves 4 or 13 residue classes respectively. Each class has precisely `P` candidate numerators `r=r₀+jAP`, where CRT fixes `r₀∈[0,AP)` and `0≤j<P`.

The backwards test generates the last 21 input digits as `−r/m mod 10²¹`. Their 20 absolute differences give an integer `z`; a possible output numerator must equal the representative of `−mz mod 10²⁰` in `[0,m]`. The forwards test reads the first 21 input digits as `floor(10²¹r/m)`; it compares the 20 internal differences with the output starting one digit later. The advanced output numerator lies in the interval `[mz/10²⁰,m(z+1)/10²⁰]`, of length less than 1. Both screens compare each surviving pair forward exactly, testing the least-significant seam and completing a full orbit if necessary.

| s | Representatives in each direction | Backwards numerical candidates | Forward numerical candidates | Compatible cycles |
|---:|---:|---:|---:|---:|
| 3 | 226,393,252 | 65,064 | 65,420 | 0 |
| 9 | 735,778,069 | 1,908,877 | 1,908,663 | 0 |

A separate 24-digit implementation tested all four classes at `s=3` in both directions. Four backwards numerical candidates fail immediately. Seven forward numerical candidates fail by the twenty-fifth digit. Both implementations return all three constant control pairs `(1,0),(4,0),(7,0)` at `P=3,s=1`. These enumerations include the word constraint but relax the remaining square requirements; absence of compatible cycles suffices to exclude each denominator.

## Earlier denominator work

W53 previously proved the multiplicative-order identity and prime-order closure for rational-polynomial index templates whose input digits have a prescribed periodic parity condition, including alternating parity forced by an output suffix of ones. W53 also used the simultaneous local order-two element as a digit-parity obstruction in that setting. Its later counting argument excludes all bounded-largest-prime denominators for cyclic words whose adjacent differences are all one. The present argument covers paired rational cyclic digit words with arbitrary absolute differences at the two H2 endpoints under consideration. The simultaneous fractional square-denominator requirement replaces the prescribed digit-parity hypothesis; the finite transition lemmas handle the residual grids. [W53 parity and lifting](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w53/runs/20261204T2236Z-a087597/parity-lift-20261205T002831Z/CHECKPOINT.md) · [W53 unit-difference counting argument](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w53/runs/20261204T2236Z-a087597/entropy-20261205T012649Z/CHECKPOINT.md).

## Replay

```sh
lean GridRotation.lean
python3 phase-digits.py
node mixed-patterns.mjs
c++ -O3 -std=c++17 mixed-search.cpp -o mixed-search && ./mixed-search
node mixed-3p-independent.mjs
c++ -O3 -std=c++17 prime-sieve.cpp -o prime-sieve && ./prime-sieve
```

Lean 4.33.1 checked all five declarations with empty axiom sets. The Lean artifact covers the four finite digit lemmas and the resulting index invariance along a forward orbit. The general order, CRT and period arguments are the written proof above. [Verification details](verification.json) record the executed checks.
