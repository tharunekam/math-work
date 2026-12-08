# Prime squares at a quarter period

Let `P=primorial x=2h`, with `x≥2`, and let `q>x` be prime. Then `h` and `q` are odd and `q²≡1 (mod 4)`. This gives an explicit coprime site on one side of `P/4`.

| Half-period | Site `n` | Range |
| --- | --- | --- |
| `h≡1 (mod 4)` | `(h+q²)/2` | All `q` |
| `h≡3 (mod 4)` | `(h−q²)/2` | `q²≤h` |

The indicated integer is odd. A prime dividing both `n` and `h` would divide `q²` by the exact signed identity `2n=h+q²` or `2n+q²=h`. The inequality `q>x` excludes that possibility. This proves the coprimality assertion in `square_site`.

## Exact block endpoints

For the indicated side of the quarter period, choose the integer square-root indices below. The lower index is open and the upper index is closed.

| Half-period | Side condition | `t` | `u` |
| --- | --- | --- | --- |
| `h≡1 (mod 4)` | `h≤2b` | `⌊√(2b−h)⌋` | `⌊√(2(b+y)−h)⌋` |
| `h≡3 (mod 4)` | `2(b+y)<h` | `⌊√(h−2(b+y)−1)⌋` | `⌊√(h−2b−1)⌋` |

For all sufficiently large `x`, if `x≤t` and `t²≤(u−t)³`, the accepted prime-gap theorem supplies `t<q≤u`. Then `b<n≤b+y`. The exact formulas in `square_corridors` keep the separate restrictions on the sieve radius, interval length and direction. At multiplier scale `t`, the gap estimate requires an interval length on the scale of `t^(5/3)`. Thus this construction reaches some subquadratic lengths and leaves the full near-linear range open. [Accepted R3.H1](https://github.com/lefttosolve2/open-math-agents/blob/29bbc75a258897458ffe4845d25150294293815c/proofs/Erdos687.erdos_687.parts.iii.R3.H1.lean)

## Separation from integral centers

Every integral center `C` has a reduced representation `C=aP/d` with `d=P/gcd(P,C)`. Since `P` is squarefree, `4∤d`. Hence `|4dC−dP|=P|4a−d|≥P`. The declaration `reduced_center_separation` states this inequality using natural arithmetic.

The integer replay quantifies the resulting distinction for a whole block. Put `E=max(|4b−P|,|4(b+y)−P|)`. An interval qualifying for an exact integral-center strip with denominator `d` is at distance at most `B=d(1+⌊√(⌈y/d⌉³)⌋)` from that center. If `d>y`, that strip has at most one progression step and cannot meet `t≥x≥2`. For each remaining divisor of `P`, the inequality `P>dE+4dB` rules out this center. The replay also checks `P>dE+4d(y+1)` on every denominator satisfying R4's near-center budget `4dx≤y`. The unrestricted R4 single-step description can represent every unit, including the sites found here. [R4](https://github.com/lefttosolve2/open-math-agents/blob/29bbc75a258897458ffe4845d25150294293815c/reductions/Erdos687.erdos_687.parts.iii.R4.lean) · [W843 single-step converse](https://github.com/tharunekam/math-work/blob/0b5f68aaeff06978d7cfd58ebc235d9aaaed727c/research/math-fleet/workers/w843/quadratic/ReducedCenters.lean)

W843's dyadic-wheel result sums reciprocal prime masses on dyadic ranges. Its prime-increment theorem extends a cover by adding primes, and its wheel reflection transports a unit or gap already given. The prime-square construction uses the odd half-period modulo four to produce the unit. [Dyadic wheel](https://github.com/tharunekam/math-work/blob/0b5f68aaeff06978d7cfd58ebc235d9aaaed727c/research/math-fleet/workers/w843/research/dyadic-wheel.json) · [Prime increments](https://github.com/tharunekam/math-work/tree/0b5f68aaeff06978d7cfd58ebc235d9aaaed727c/research/math-fleet/workers/w843/prime-increments) · [Wheel reflection](https://github.com/tharunekam/math-work/blob/0b5f68aaeff06978d7cfd58ebc235d9aaaed727c/research/math-fleet/workers/w843/quadratic/WheelReflection.lean)

## Checks

`node replay.mjs` reproduces `integer-replay.json`. Trial division and integer square roots checked 6,463 cases meeting the actual prime-gap and corridor inequalities. Of these, 5,443 also satisfied the first-half and large-offset tests and separated from all integral-center strips as above. A further 217 had `y<x²` and 40 of those had `gcd(b,P)=1`. A positive-side example is `x=19, b=2425121, y=200, q=23, m=66`. A negative-side example is `x=17, b=127319, y=163, q=19, m=128`.

The Lean source is awaiting native verification. With the pinned OMA and initialized Formal Conjectures checkouts, run the following command. It compiles both canonical dependencies from their audited Git blobs, writes each full log and exit code, and checks the axiom reports for all three exported declarations.

```sh
python3 check.py /path/to/open-math-agents /path/to/formal-conjectures /path/to/new-receipt-directory
```
