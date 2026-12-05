# Positive leading-square constructions and the trailing denominator obstruction

There are infinitely many distinct secondary coefficients that pass the exact leading-square test. A second obstruction eliminates all constants for five simple cubic examples. It also restricts the constant term of **every** rational-polynomial index, independent of its degree.

## A constructive family for the leading coefficient

For each normalized leading coefficient `α=4/3,10/3,20/3` let `b=8,5,2` respectively. Take any nonconstant cyclic walk on the decimal digits with every adjacent difference equal to two, including the wrap, and choose its last digit to be `b`. Let `x` be the ordinary pure fraction obtained by repeating that word. Set

    β = (x − b/9)/α.

Then `b10^s/9+αβ=b(10^s−1)/9+x`: the integer prefix at the correction scale consists precisely of `s` copies of `b`. Its edge to the first recurring digit and every edge thereafter have value 2. Thus the leading limit from [DENSITY.md](DENSITY.md) is **K=2/9**, and the leading discriminant coefficient is exactly `8K=(4/3)²`.

Each choice of `b` admits walks of unbounded primitive period. With last digit 2 or 5, alternate between `b` and `b+2` many times and insert once the two-step excursion from `b` through `b−2` back to `b`. At `b=8`, alternate between 8 and 6 and insert once the longer return `8,6,4,6,8`. The exceptional digit appears once per complete word, so the words are primitive and give distinct coefficients. In particular the two-digit loops give the following positive controls.

| α | b | β |
|---:|---:|:---|
| 4/3 | 8 | −5/33 |
| 10/3 | 5 | −2/33 or 2/33 |
| 20/3 | 2 | −1/33 or 1/33 |

These exact squares concern the leading coefficient; the remaining coefficients must satisfy the full polynomial square identity.

## The constant term of an arbitrary polynomial

Suppose a nonconstant `P∈Q[X]` gives nonnegative integer indices `P(10^k)` and triangular outputs for infinitely many `k`. Put `γ=P(0)` and write `v` for its reduced denominator. The constant is integral at 2 and 5: on the given unbounded sequence the nonconstant terms of `P(10^k)` tend to zero in both local fields, and the indices are ordinary integers. Thus `gcd(v,10)=1`. If `γ=N/v` in lowest terms then

    T(γ) = N(N+v)/(2v²)

has reduced denominator exactly `v²`, since the product in the numerator is even and both factors are coprime to `v`.

On one eventual exponent progression the [polynomial criterion](../RIGIDITY.md) writes `D(T(P(10^k)))=H(10^k)`, with `8H(X)+1` a rational polynomial square. In particular `8H(0)+1` is a rational square. The low decimal digits of `T(P(10^k))` converge, digit by digit, to the 10-adic expansion of `T(γ)`. Indeed their rational difference tends to zero to arbitrarily high order at both 2 and 5. At each fixed place the input eventually has more than enough significant digits. Its low output digits therefore converge to the corresponding adjacent absolute differences of those 10-adic digits. The resulting 10-adic number is `H(0)`, also by continuity of the polynomial `H`.

For clarity, the 10-adic digit extraction at a reduced rational `U/V` with `gcd(V,10)=1` takes the unique digit `a≡U/V mod 10` and replaces `U` by `(U−aV)/10`. The new numerator eventually enters the finite interval `[−V,0]` and becomes periodic there. The purely recurring part has ordinary fraction equal to the negative of this eventual rational when its least-significant-first block is read in reverse order: repeating a block of value `C` in base 10 over the 10-adic integers has value `C/(1−10^w)`. Ordinary cyclic differences are the reversed recurring 10-adic differences up to rotation. Removing the finite prefixes, reversing the orientation in this manner, and changing sign leave the relevant reduced denominators unchanged. Thus there is an ordinary cyclic input fraction of reduced denominator `v²` whose cyclic difference fraction has square reduced denominator: the latter follows from `8H(0)+1` being a rational square at every prime coprime to 10. A zero or nine recurring output gives denominator 1 under either expansion convention.

If `ord_(v²)(10)≤200`, the [complete cyclic-denominator theorem](CYCLIC_DENOMINATORS.md) forces `ord_(v²)(10)=ord_rad(v)(10)`. The certified repunit factors show that every prime in `v` belongs to `{3,7,11,13,37}`, since its square divides a repunit difference of width at most 200. The orders modulo those primes are respectively 1,6,2,6,3. For each `p∈{7,11,13,37}` the order modulo `p²` contains the extra factor `p`, as verified directly by the orders 42,22,78,111. None of the indicated prime orders supplies such a factor. Therefore `v=3^a`. At 3, order modulo 9 is one, whereas 10 is already nontrivial modulo 27, so `a≤1`. In summary:

    Every infinite polynomial family has den(P(0)) equal to 1 or 3,
    or ord_(den(P(0))²)(10) > 200.

The range concerns the period of the squared denominator, not the size of the denominator.

## Consequence for the positive cubic controls

For any of the five pairs above and any exponents `d>j>0`, consider `P(X)=αX^d+βX^j+γ`. Integrality at even a single `10^k` gives `γ=n−α10^(dk)−β10^(jk)`. Only the term containing `β` has a pole at 11 and it has exact denominator exponent one there. No other prime except possibly 3 can remain in the denominator of `γ`, and its exponent at 3 is at most one. Hence `v=11` or 33, in either case `ord_(v²)(10)=22`. The preceding theorem rules out infinitely many hits for **every** choice of `γ`. This covers the cubic case `d=3,j=1` without a search over constants. Further nonconstant terms can cancel the pole, leading to the next test.

## Quintics matching both endpoint squares

Take the same five `α,β`, integers `J,c`, and

    P(X) = α(X⁵−1) + β(X³−X) + JX + c.

These indices are integral at `X=10^k`: `3|X⁵−1` and `33|X³−X`. The highest correction gives the rational square already constructed. Now `P(0)=c−α` has denominator three. At this denominator the recurring 10-adic triangular input digit is constant, so `H(0)` is a nonnegative integer. Computing its decimal differences and testing `8H(0)+1` gives exactly 16 surviving constants in `−1000≤c≤1000` for each leading coefficient. For example, at `α=4/3, β=−5/33, c=0`, one has `T(−4/3)=2/9`, with units digit 8 and every higher 10-adic digit 7. Consequently `H(0)=1` and `8H(0)+1=9`, together with the positive leading square `16/9`.

For `−32≤J≤32` this is a box of 650,325 polynomial representations. The trailing test leaves 5,200 families. To test the full identity it suffices to evaluate one stable exponent in each residue class modulo 22.

**Uniform stability.** The coefficients of `M(X)=T(P(X))` have common denominator 2178 and absolute values less than 600,000: the sum of absolute coefficients of `P` is less than 1046, giving the bound `(1046²+1046)/2`. The residues of `10^k` modulo `2178=2·1089` depend only on `k mod 22` for `k≥1`. At `k≥110` the negative-power tail in each `M(X)/X^j` has absolute value at most `600000/(X−1)<1/2178`; its nonzero sign is fixed by the first nonzero coefficient, with the same tail estimate after rescaling. Thus the base-`X` block floors have fixed offsets on each class and each block is `λX+μ`, `0≤λ≤1`, with denominator of `λ` dividing 2178 and `|μ|≤600001`.

The fractional digits of `λ` have preperiod at most one and period dividing 22. For nonterminating `λ` the recurring word has a nonzero digit and a digit other than nine. Passing from the padded `floor(λX)` to the actual block adds a fixed integer of magnitude below `10^7`; it changes at most seven final digits plus one more period of 22 digits for a carry or borrow. Hence the suffix edited by the addition and the intervening repeated word are stable in the full range `k≥110`. The possible terminating fractions are 0, 1/2 and 1, for which the same conclusion follows directly from the finite adjustment to a zero or nine run. After at most three leading zero digits have been removed in the first nonzero nonterminating block, the stable middle still has more than two full periods. A leading fixed-integer block is simply written without padding. The adjacency and geometric-sum argument in [RIGIDITY.md](../RIGIDITY.md) now gives one rational polynomial output on each class for **every** `k≥110`. If one such class had infinitely many hits, its discriminant polynomial would be a square and would give an integer square at its sample `110≤k≤131`.

The [GMP verifier](quintic-controls.cpp) checked all 114,400 remaining family/class samples. Of these 12,614 passed a preliminary modulus-30030 square test and **none** had an exact square discriminant. The [independent verifier](quintic-residues.mjs) computes the trailing constants by inverting 9 modulo `10^12` instead of the digit recurrence and uses separate prime-modulus witnesses on the full discriminants. Every sample had a nonsquare residue at a prime at most 71. Both implementations agreed on every trailing constant. The [machine-readable receipt](quintic-checks.json) records the constants and the first witnessing prime counts. Thus no member of this bounded quintic box gives an infinite family, although both endpoint discriminants are squares for its 5,200 surviving controls.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror quintic-controls.cpp -lgmpxx -lgmp -o quintic-controls
./quintic-controls
node quintic-residues.mjs
```

The infinite construction here is for the leading square condition. An unbounded family satisfying the full polynomial identity or the original triangularity question remains open.
