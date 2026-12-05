# Four necessary congruences for a two-digit periodic word

Suppose a nonconstant upper word of primitive width `w` uses just the two digits `l` and `l+a`, with `1≤a≤9`. Encode them by bits zero and one. Let `Cᵤᵥ` be the base-ten number with ones at positions `i` whose ordered cyclic pair of bits is `(xᵢ,xᵢ₊₁)=(u,v)`, and zeros elsewhere. The crossing at the seam is included.

If both the input and difference endpoints have square reduced denominators, then

```
sf(10ʷ−1) divides a C₀₀, a C₀₁, a C₁₀, a C₁₁.
```

In particular this holds for all registered H2 upper words. Each of the four ordered transition types that occurs must occur at least three times, and its locations must span at least seven consecutive cyclic positions when `w≥7`. This also constrains equal-digit adjacencies. For example, a word cannot have precisely two adjacent high-high pairs at two arbitrarily separated locations, irrespective of the numbers of switches or low-low pairs.

## Identity for all words

Write `s=sf(10ʷ−1)`, `R=(10ʷ−1)/9`, and let `B,U,V` be the word value and its unsigned positive and negative jump sums in the units-first orientation. We always have `s|R`. Indeed division by nine is irrelevant for every prime other than three. When three occurs in `s`, its valuation in `10ʷ−1` is odd and at least three since nine divides `10ʷ−1`.

Now `B=lR+a(C₁₀+C₁₁)`, `U=aC₁₀`, `V=aC₀₁`, and `R=Σ Cᵤᵥ`. Taking integer linear combinations gives the exact identity

```
gcd(s,B,U,V) = gcd(s,aC₀₀,aC₀₁,aC₁₀,aC₁₁).
```

A square reduced denominator for `B/(10ʷ−1)` implies `s|B`. The two endpoint square-denominator conditions imply `s|U,V` by the cyclic signed-edge argument. Thus the common gcd equals `s`. The direct replay verifies the gcd identity on all 368,550 word–alphabet pairs of widths one through twelve, including leading zeros, cyclic rotations and degenerate constant words. Run `python3 -I binary_transitions.py`. [Endpoint argument](RESULT.md)

## Consequences for one transition type

Suppose a nonempty mask is contained in an arc of `h` places. Rotation multiplies its value by a unit modulo `s`; the rotated value is between one and `(10ʰ−1)/9`. Hence `s≤a(10ʰ−1)/9≤10ʰ−1`. Since `s>10⁶` at width at least seven, this requires `h≥7`. A single occurrence would force `s|a`, contradicting `s≥11` for every `w≥2`. [Full squarefree order and finite classification](FULL_ORDER.md)

If a given pair occurs exactly twice at cyclic separation `j`, put `g=gcd(w,j)`, `m=w/g`. From `s|a(1+10ʲ)` one obtains `s|a(10^{2j}−1)`. The only primes of `a` coprime to ten are three and seven, whose orders divide six. Since ten has order `w` modulo `s`, this implies `m|12`. Set `T=2a`. For a prime `p` of odd valuation in `10ᵍ−1`, either `p|m`, or it retains odd valuation in `10ʷ−1`, because the cofactor is `m mod p`. In the latter case `p|a(1+10ʲ)` and `g|j` give `p|2a`. Therefore `sf(10ᵍ−1)≤mT≤216`. The classification of small squarefree parts gives `g≤3`. The resulting `w≤36` is already covered by the exact width screening. [Equal progressions](EQUAL_PROGRESSION.md) · [All square-denominator pairs through width 376](https://github.com/tharunekam/math-work/blob/9cbf9234b026d01f367e165faf1e71456b1a5b1c/research/math-fleet/workers/w125/h2-no-lift/SQUARE_DENOMINATORS.md)

The same argument transfers the 177-coset exclusion to **each** nonempty ordered-pair mask. If its locations lie in a coset of size `m` and spacing `n=w/m`, then `sf(10ⁿ−1)|rad(mT)` with `T=a·(number of occurrences)≤9m`. To see this, a prime in `sf(10ⁿ−1)` either divides `m` or retains odd valuation in `10ʷ−1`; in the latter case reduce the rotated mask modulo that prime. Thus the finite argument for grid orders at most 177 applies verbatim, including to low-low and high-high pairs. In particular, every present transition type needs a containing coset of at least 178 places. [Full grid-order certificate](../grid-through-177/RESULT.md)
