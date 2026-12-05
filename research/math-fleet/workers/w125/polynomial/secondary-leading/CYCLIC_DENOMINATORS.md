# Denominator exclusions for a rational secondary coefficient

Fix a centered rational polynomial index with first terms `P(X)+1/2=αX^d+βX^j+…`, where `d>j≥0`, `α∈{4/3,10/3,20/3}`, and `β=t/q≠0` is in lowest terms. Let `b=8,5,2` for the three leading coefficients respectively. Choose a sufficiently large positive integer `s` and set

    z = b 10^s/9 + αβ.

Write `D` for the part coprime to 10 of the reduced denominator of `z`, `w=ord_D(10)`, with `ord_1(10)=1`. The value of `D` is independent of `s`: increasing `s` by 1 changes `z` by the integer `b10^s`. For nonterminating `z`, `w` is the primitive period of its fractional digits after the finite preperiod.

If infinitely many exponents give triangular outputs, then the following restrictions hold.

* At any width, let `S(w)` be the product of primes whose squares divide `10^w−1`. One must have `w=lcm(ord_rad(D)(10),ord_S(w)(10))`.
* For every `w≤200`, the stronger identity `w=ord_rad(D)(10)` is necessary. No odd primitive period `1<w≤200` can occur.
* For `2<w≤200` with `22∤w`, **every cyclic adjacent difference in the recurring digits of z must equal 2**. At widths divisible by 22, the only additional possible primitive period of the recurring difference word is 22.
* Consequently, no numerator can work when the prime-to-ten part of the reduced denominator `q` is `9,27,81,243`, or `p²` or `3p²` for any `p∈{7,11,13,37}`. Arbitrary powers of 2 and 5 in `q` are permitted in each of these exclusions. The general order and digit tests cover many further denominators.

These are necessary conditions on the polynomial family, uniform in its degrees and lower coefficients. Passing them does not give an infinite family.

## Why the cyclic difference denominator must be a square

The [leading correction argument](DENSITY.md) gives a rational limit `K=I+F`. Its decimal digits consist of the edge differences after the leading repdigit is followed by the limiting expansion of `z`, with the decimal point aligned at the correction scale. If `K>0`, infinitely many hits require `8K` to be a rational square by the fixed-polynomial criterion. If `K=0`, the square condition holds as well.

Let `e` be the reduced denominator of the purely periodic fraction represented by the cyclic absolute differences of the recurring digits of `z`. After enough ordinary decimal shifts the digits of `K` are these cyclic differences. The first edge of a tail can use the preceding finite prefix; advance one more digit to remove that seam. For primes coprime to 10, integer parts and ordinary decimal shifts do not change the denominator exponents, so `e` has exactly the prime-to-ten part of the denominator of `K`. When the recurring differences are all zero or all nine their fraction is the integer zero or one and `e=1`, even if the chosen expansion of `K` terminates. Multiplication by eight does not affect prime-to-ten valuations. Thus `e` must be a perfect square, and `e|10^w−1`.

If `z` terminates, approaching its value from below gives a recurring tail of nines and approaching from above gives zeroes; at an integer the integer prefix changes by one. Both recurring difference tails are zero. If `z` does not terminate its recurring word is unambiguous. All denominator-family exclusions below have `D>1` with `w>1`, so neither convention introduces an exception.

Apply the [arbitrary-word period theorem](../../h2-no-lift/DECIMAL_WORDS.md) to the recurring input and its cyclic absolute differences. The reduced denominators are `D` and `e`. Hence `w=lcm(ord_rad(D)(10),ord_rad(e)(10))`. Since `rad(e)|S(w)` and `S(w)|10^w−1`, replacing `rad(e)` by `S(w)` gives the first necessary identity.

## Complete check through period 200

The two W125 repunit certificates give all factors of `10^w−1` through width 200. The [widths 1–100 packet](../../h2-screen/README.md) verifies their prime factors by Lucas certificates; the [widths 101–200 packet](../../runs/a087597/periods101-200/RESULT.md) uses Lucas and elliptic-curve certificates. Replaying the exact products gives the following nontrivial orders of `S(w)`. At the other 184 widths its order is 1.

| order of 10 modulo S(w) | widths |
|---:|:---|
| 2 | 22, 44, 66, 88, 110, 132, 154, 176, 198 |
| 3 | 111 |
| 6 | 42, 78, 84, 126, 156, 168 |

To enforce the fact that a fraction must actually be a sequence of cyclic digit differences, the [finite verifier](verify-cyclic-denominators.py) enumerates every reduced `a/e` with `e>1` square and dividing `10^w−1`. The maximum square denominator in this range is 12,321. With its width-`w` padded digit sequence as prescribed edge labels, start at each of the ten input digits, traverse edges of the required absolute size, and accept precisely when the walk returns to the start. This is exact for cyclic words, including a wrap between the last and first input digit. The first algorithm uses long division and forward bit masks. The second forms the padded numerator `a(10^w−1)/e` directly and searches a reversed graph by explicit digit choices. For each width the complete counts are the program's JSON output.

The algorithms agree on all **31,182** reduced fractions counted by width, of which **1,810** give a closed walk. Only the following square denominators `e>1` occur.

| width condition | possible nontrivial denominators |
|:---|:---|
| odd w | none |
| even w not divisible by 22 | 9 |
| w divisible by 22 but not 44 | 9, 1089 |
| w divisible by 44 | 9, 121, 1089 |

For `e=9`, all six unit numerators give closed walks at every even width. For `e=1089`, the count is 66 at widths 22,66,110,154,198, and 154 at widths 44,88,132,176. For `e=121`, 66 numerators give closed walks at those same latter widths. These counts only test closed walks; the square numerator condition can remove more cases.

All possible `rad(e)` divide 33, whose order is 2. Hence `w=lcm(ord_rad(D)(10),1 or 2)`. The quotient `ord_D(10)/ord_rad(D)(10)` is odd, since lifting from each odd prime of `D` only adds powers of that same odd prime. It follows that `w=ord_rad(D)(10)` throughout this range.

When `e=1` the cyclic difference word is identically 0 or 9; this forces a constant input or an alternating pair 0,9, of respective primitive periods 1 or 2. At `e=9` the difference word is the repetition of a unit digit `h`. A nonzero constant difference produces an even-length closed walk, since each component of the corresponding digit graph is a path. The square condition additionally forces `h≡2 mod 3`: for some nonnegative shift `k`, one has `10^kK=J+h/9` with an integer `J`. Then `8(9J+h)/10^k` is a rational square and its 3-adic unit residue is `2h mod 3`, which must be 1. Thus `h∈{2,5,8}`. At 5 and 8 each nontrivial component is a single edge, forcing the input primitive period to be 2. Finally `ord_121(10)=ord_1089(10)=22`. This proves the two digit-period restrictions.

## Entire reduced-denominator families

For `q=2^u5^v3^a` with `2≤a≤5`, the numerator of each possible `α=A/3` is a unit at 3, as are `t` and `b`. The 3-valuations of the two terms of `z` are exactly −2 and `−(a+1)`, so no cancellation is possible at 3. Thus `D=3^(a+1)` and `w=3^(a−1)∈{3,9,27,81}`, while `ord_rad(D)(10)=1`. Both the lifting restriction and the odd-width exclusion apply.

Now take `q=2^u5^v3^a p²` with `a=0` or 1 and `p∈{7,11,13,37}`. Since `p∤A` and `p∤t`, the two summands of `z` have respective `p`-valuations at least 0 and exactly −2; no cancellation can remove `p²`. At 3, if `a=0` the first summand has valuation −2 and the second has valuation at least −1, so exactly 9 remains. When `a=1` both summands have valuation −2 and cancellation may leave a factor `1,3` or 9. Thus `D=3^i p²` for some `0≤i≤2`. The possible 3-factor has order one and does not affect the table.

| p | ord_rad(D)(10) | w = ord_D(10) |
|---:|---:|---:|
| 7 | 6 | 42 |
| 11 | 2 | 22 |
| 13 | 6 | 78 |
| 37 | 3 | 111 |

The distinct columns contradict the necessary order identity. Every positive and negative reduced numerator is included. Additional examples follow from the odd-period test without index lifting: if the prime-to-ten part of `q` is 41, then `D=9·41` has primitive period 5, and every numerator is excluded.

For a direct decimal check, take `α=4/3, β=1/9, s=1`. Then `z=244/27=9.037037…`. Its recurring difference word is `734`, of reduced denominator 999, which is not a square. For `β=1/49` instead one has `z=3932/441`, and the recurring 42-digit difference numerator `385690204122433353141236510216121773453141` is coprime to `10^42−1`. These individual examples illustrate the family-wide restrictions above.

Run `python3 -I verify-cyclic-denominators.py`. The independent factorizations, exhaustive word test and unrestricted radical-period proof have distinct roles; no positive solution of the infinitude problem is asserted.
