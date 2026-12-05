# A fourth base-ten Wieferich prime is necessary

Let a nonconstant circular decimal word and its circular absolute-difference word represent recurring fractions of square reduced denominators. Write `V²` for the least common multiple of those denominators. Then **the largest prime factor of V is a base-ten Wieferich prime outside the list 3, 487, 56,598,313**. The two words may have different denominators and arbitrary numerator square classes.

The [previous exact sieve](README.md) found precisely these three exceptional primes through 509,384,817. Thus a prime factor of V must exceed that limit. Separately, OEIS A045616 reports that no further base-ten Wieferich prime occurs below `1.172·10^14`. The latter range is the external search reported there. [OEIS A045616](https://oeis.org/A045616)

The [unrestricted decimal order identity](DECIMAL_WORDS.md) shows that the largest prime of V has the Wieferich property. The [two-square-denominator theorem](SQUARE_DENOMINATORS.md) excludes largest primes 3 and 487. It also excludes the pure case `V=P` and first mixed case `V=3P`, where `P=56,598,313`. This packet eliminates all remaining cases with largest prime P. These are restrictions on a proposed sufficient construction and on polynomial endpoints. The catalogue infinitude question remains open.

## The denominator list

When P is largest, the order-closure proof allows

    V = P · 3^a · (a squarefree product of 7, 11, 13, 23, 31, 127, 487, 599),    0≤a≤3.

Requiring `ord_(V²)(10)=ord_rad(V)(10)` leaves precisely 252 choices. The arithmetic is recomputed from prime powers and exact modular orders in [the support replay](local-phase-supports.py). In particular every such V satisfies the classical Wieferich-number congruence `10^φ(V)≡1 mod V²`. The general theory of these numbers predates the present argument. Siavashi's thesis, following Agoh, Dilcher and Skula, records the base-ten prime-support closure for the broader Euler-quotient condition. The stronger order identity and the decimal digit tests here are the restrictions being used. [Siavashi, *On the solutions of certain congruences*, §2.3 and Table A.2](https://opus.uleth.ca/server/api/core/bitstreams/5c1d0da1-75f6-435e-a7f3-9945429acd97/content)

## A local collection of phases

Fix a prime `p∥V` and an order `h>1` dividing `ord_(p²)(10)`. Optionally select a second prime power `s^(2a)∥V²`. Set T to the least common multiple of the order of ten modulo the entire remaining part of V² and `ord_(p²)(10)/h`. Check directly that `10^T` has order exactly h modulo p². In the optional second factor put `Δ=10^T−1 mod s^(2a)`, and check

    Δ² ≡ 0 mod s^(2a),       t Δ ≡ 0 mod s^(2a),       t|h.

Without this factor take `t=1`. Both congruences and all multiplicative orders are recomputed for every indicated denominator. They imply `(10^T)^j≡1+jΔ mod s^(2a)`. On the remaining part of the modulus, every one of these h phases acts as the identity.

Write `g` for a generator of the unique subgroup of order h in the units modulo p². It may replace `10^T` by reindexing j by a unit modulo h. The optional principal component remains linear in j under that reindexing because t divides h. The Chinese remainder theorem, in the additive coordinates of a recurring fraction, gives the following necessary condition. There are two real offsets α and β, residues a and b modulo p², and slopes c and f modulo t, such that the h input phases and aligned output phases have the forms

    x_j = {α + a g^j/p² + c j/t},
    y_j = {β + b g^j/p² + f j/t},                 0≤j<h.

Here braces denote fractional part. Indeed, the additive embedding of each CRT coordinate into the circle has a fixed unit coefficient divided by its prime-power modulus. The constant terms at the other coordinates combine into a single offset. The second prime power contributes one fixed offset and a multiple of j/t. The program permits every real offset and all slopes, including ones the original numerator could never realize.

Because both reduced denominators are squares, **each of a and b is either zero or a unit modulo p²**, and at least one is a unit because p divides the minimal joint root denominator. The output is advanced by one decimal place so its first digit equals the difference of the first two digits of the corresponding input. This preserves all denominator conditions. The condition must continue to hold at subsequent ordinary decimal shifts. If the output were all nines, its input would alternate 0 and 9 and have reduced denominator 11, so that endpoint convention introduces no extra case.

One can enumerate a and b up to multiplication by g: rotating the h coordinates sends a representative to the next element of its coset, and adds a constant to the linear term, absorbed by the unrestricted offset. All relative cyclic rotations of the two profiles must be retained. When `t=1` and `a=0`, the inputs on the entire local orbit are identical. Their aligned infinite difference tails are identical, forcing `b=0` and contradicting minimality. The separated prefix verifier can omit this case for t=1. The combined slope verifier includes zero input and zero output coefficients, discarding only the pair with both zero.

## Exact finite checks

Put `N=p²t` and `z_j=(t a g^j + p² c j) mod N`, and define the analogously indexed output offsets. As a real translate varies, its leading two input digits can change only at grid points `k/100−z_j/N` modulo one. The leading output digit changes at `k/10−z_j/N`. The verifiers represent every breakpoint as an integer multiple of `1/(100N)` or `1/(10N)`, respectively. They sweep the complete half-open cells, including those containing translates exactly on a decimal breakpoint, for every input and output coset and slope.

To test several edges, the [shift implementation](local-phase-affine.cpp) maps the surviving offset rectangles under multiplication by ten on the two circles and intersects them with the next decimal breakpoints. Its first pass uses the sum of integer weights of cyclic digit triples as an invariant under rotation. The invariant can only introduce additional candidates. All surviving aligned digit vectors are compared exactly before refinement. The [prefix implementation](local-phase-prefix.cpp) and its [linked-prime version](local-phase-affine-independent.cpp) instead choose the minimum cyclic rotation of an actual digit vector, retaining up to 17 digits. Every match is then aligned and compared exactly. Further edges are checked by reading longer input and output prefixes on the original untranslated coordinate scale. Endpoints, whole circles, and coincident breakpoints are included. Differences in rectangle subdivision can give different positive intermediate counts; each test checks whether any rectangle survives.

| Modulus p² | Orbit h | Linear slope denominator t | Aligned rectangles after the first edge | First depth with none |
|---:|---:|---:|---:|---:|
| 31² | 5 | 1 | 45,250 | 5 |
| 127² | 7 | 1 | 207,772 | 4 |
| 23² | 11 | 1 | 96 | 2 |
| 487² | 27 | 1 | 0 | 1 |
| 599² | 23 | 1 | 6 | 2 |
| 599² | 13 | 1 | 12,810 | 3 |
| 23² | 11 | 11 | 740 | 2 |
| 127² | 7 | 7 | 8,850,163 | 4 |
| 487² | 9 | 3, output slope 0 | 2,029,866 | 4 |
| 487² | 9 | 3, output slope 1 | 1,842,759 | 2 |
| 487² | 9 | 3, output slope 2 | 1,852,739 | 2 |

The first six rows eliminate 240 of the 250 supports still open after the two previous direct checks. The last ten require the linked-prime analysis. The (23², 11) row eliminates six of these. The (127², 7) row eliminates three further supports. The last is `V=27·487·P=744,211,217,637`. Here taking an orbit of order nine at 487² makes the component modulo 3⁶ an arithmetic progression with slope denominator three. Testing all three output slopes eliminates it. In the final slope-zero check just two of the original two million first-edge rectangles survived the third edge, and neither survived the fourth.

As a positive control for the general translated-orbit verifier, take p=3, h=3 and t=1. The subgroup modulo nine has residues 1,4,7. Select the common translate so that the inputs are `1/99,34/99,67/99`, with decimal words 01, 34, 67. All three aligned difference fractions equal 1/9, using zero local output coefficient. This exact infinite local example survives every finite prefix check. At four edges both independent implementations retain positive rectangles. This control tests the profile comparison itself; ten has order one modulo nine, so it is not a candidate for the prime-support theorem.

## Reproduction

Compile the three C++ files with a C++17 compiler. The complete integer order and pattern check and the two independent routes for each of the nine tests use the following commands. For the last case the three shards partition the possible output slopes. The separate six-case prefix checker uses less memory for the large prime-square moduli.

```sh
c++ -O3 -std=c++17 local-phase-affine.cpp -o phase
c++ -O3 -std=c++17 local-phase-prefix.cpp -o prefix
c++ -O3 -std=c++17 local-phase-affine-independent.cpp -o independent
python3 -I local-phase-supports.py
while read p h k; do
  ./phase "$p" "$h" 1 "$k"
  ./prefix "$p" "$h" "$k"
done <<'CASES'
31 5 5
127 7 4
23 11 2
487 27 1
599 23 2
599 13 3
CASES
for checker in ./phase ./independent; do
  "$checker" 23 11 11 2
  "$checker" 127 7 7 4
  for slope in 0 1 2; do "$checker" 487 9 3 4 "$slope"; done
  "$checker" 3 3 1 4
done
```

[Machine-readable results](local-phase-results.json) record both replays. The conclusions transfer to any nonconstant H2 upper word and to a nonconstant ordinary period obtained from the 10-adic low digits of a rational-polynomial triangular pair, as in the [general square-denominator theorem](SQUARE_DENOMINATORS.md). For a polynomial family the alternative remains that the input constant has denominator 1 or 3 and its output-index constant is integral.
