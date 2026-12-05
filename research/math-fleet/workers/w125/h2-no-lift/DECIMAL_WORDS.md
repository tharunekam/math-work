# The denominator of any cyclic decimal word and its digit differences

Let `B` be a width-`w` decimal word, retaining initial zeros. Let `E` be the word of its cyclic absolute differences, with each difference attached to the later digit. For numeric word values and `Q=10^w−1`, put

    m = lcm(den(B/Q), den(E/Q)) = Q / gcd(Q,B,E).

**The primitive period of B equals ord_rad(m)(10).** Equivalently, `ord_m(10)=ord_rad(m)(10)`. Use order 1 at modulus 1. This applies to every decimal word, with no triangularity or square hypotheses.

In the H2 application the simultaneous rational square constraints imply the additional condition `m=v²`, with `v` the least common denominator of the two roots. That separate step explains why the unrestricted word theorem gives strong prime restrictions for H2. A single word by itself need not satisfy the order identity at its own reduced denominator.

## Proof without square classes

Write the fractional input and difference values as `r/m,e/m`. If the difference word repeats nines, retain that expansion, allowing `e=m`; a constant zero output uses `e=0`. At every `p|m`, at least one of `r,e` is a unit modulo `p`, by the definition of the least common denominator. Every ordinary decimal shift multiplies both residues by 10 and preserves the cyclic difference relation. These are the only numerator hypotheses needed below. Constant input words have period one and reduced denominators dividing 9, so satisfy the theorem immediately.

Take `p^a∥m`, `M=m/p^a`, `t=v_p(10^(p−1)−1)`, `k=v_p(ord_M(10))`, and `N=p^max(0,a−t−k)`. Since `m|Q`, all its primes are odd and coprime to 10. Let `H=lcm(p−1,ord_M(10))`. By lifting, `v_p(10^H−1)=t+k`. Hence the powers of `10^H` are 1 modulo `M` and, modulo `p^a`, give all residues congruent to 1 modulo `p^min(a,t+k)`. This uses only the order formula for a principal unit at an odd prime and the Chinese remainder theorem. Thus all `1+jm/N`, `0≤j<N`, are ordinary phase multipliers.

Suppose `N>1`. If `p|r`, the input takes fewer than `N` values under this family while the `p`-unit `e` takes precisely `N`. Identical input tails give identical difference tails after their first edge. Dropping one digit is injective on residue tails because 10 is invertible modulo `m`. This is impossible, so `p∤r`.

The input phases therefore give a translated grid of `N` equally spaced points. The output, advanced one digit so its first edge lies *inside* the input tail, gives a grid of `N'=N/gcd(e,N)` equally spaced points, each repeated `N/N'` times. After ordering the input points, the output index has the form `s j+b mod N'`, where `s` is invertible modulo `N'`: in the multiplier parameter the sorted input coordinate changes by the unit `r mod N`, and the output coordinate by the unit `10e/gcd(e,N) mod N'`. The constant expansions at the output are included at `N'=1`.

For `N≥100` all two-digit input prefixes occur, so all ten differences occur and `N'≥10`. The output grid gives digit 9 frequency at least `floor(N'/10)/N'≥1/19`. Only prefixes 09 and 90 give a difference 9, so its frequency is at most `2ceil(N/100)/N≤0.04`, a contradiction. For `1<N<100` the [finite affine-grid check](../h2-orbits/grid-and-primes.mjs) covers every coprime-to-ten `N`, all divisors `N'`, all possible offsets in the two-digit input and single-digit output grids, and every invertible slope and offset in the sorted output order. The only possibilities are `(N,N')=(3,1),(9,1)`. This use of the check needs no restrictions on either square class.

In those two cases every point has the same output tail, at every ordinary phase. Write `y={Nx}` at an input phase `x`, and sort the input points as `(j+y)/N`. For successive digits `d,f` of `y`, an ordinary shift changes the sorted index to `j'=(10j+d) mod N`. The common output edge means `|floor((10j+d)/N)−floor((10j'+f)/N)|` is independent of `j`. The [kernel-verified digit lemmas](GridRotation.lean) then imply `N|f`. The base tail is periodic; apply the same fact to the preceding phase to obtain `N|d` at every position. Since `N|9`, every ordinary shift preserves the sorted index. This contradicts the `N` phase multipliers acting transitively on the sorted grid. Hence `N=1` without exception.

Thus `a≤t+k` for every `p^a∥m`. Lifting the order of 10 from `p` to `p^a` adds a factor `p^max(0,a−t)`, whose exponent is at most `k`. This `p`-factor already occurs in the least common multiple of the orders modulo the other primes: raising a distinct prime `q` to a power changes its order only by a power of `q`. Taking the least common multiple over all `p^a∥m` gives `ord_m(10)=ord_rad(m)(10)`. Finally the period of the cyclic differences divides the input period, while the least common multiple of the periods of the two fractions is `ord_m(10)`. This proves the assertion about the primitive input period.

## Checks designed to catch a counterexample

[The direct verifier](word-periods.mjs) enumerates every width-1 through width-7 word, including padding, repeated words, zero, and all nines. Across 11,111,110 words it finds no exception. The input-alone order did lift for 18 width-three words and 198 width-six words. In every case the combined denominator restored the full period at its radical.

A separate targeted search uses the preceding [certified repunit factorizations](../h2-screen/lucas100.json). Among divisors `p^a` and `p^a q` of `10^w−1` for `w≤100`, it selects 108 distinct denominators for which the input-alone order exceeds the radical order. It tests 1,301 unit numerators at those denominators, including representatives near half, one-third and the end of the unit interval. All combined denominators satisfy the theorem. For example, `1/49` has primitive period 42 although 10 has order only 6 modulo 7. Its cyclic difference denominator is `10^21−1`, divisible by 43; the order at 43 is 21, giving the missing factor 7. Together with the order 6 at the input prime 7, the radical recovers period 42.

Run `node word-periods.mjs`. The finite checks supplement the proof for unbounded widths.
