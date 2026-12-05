# A sharp squarefree bound and an exclusion for adjacent rises

For all integers `w≥3`, the squarefree part of `10^w−1` is at least **111**. Equality occurs at `w=3`, since `999=111·3²` and `111=3·37`. Consequently, each sign of the digit changes in a nonconstant H2 upper period must occur outside every single pair of adjacent cyclic positions. This excludes all periods with exactly two neighboring rises and no other rise, and all periods with exactly two neighboring falls and no other fall.

## Proving the integer bound

Write `10^w−1=s z²` with `s` squarefree. Here `s` is coprime to ten, `z` is odd and `s≡7 (mod 8)`. Below 111 the only candidates are

```
7, 23, 31, 39, 47, 71, 79, 87, 103.
```

The following multiplicative orders of ten follow by repeated multiplication modulo the indicated prime.

| Prime | 7 | 13 | 23 | 29 | 31 | 47 | 71 | 79 | 103 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Order | 6 | 6 | 22 | 28 | 15 | 46 | 35 | 13 | 34 |

**Even orders.** The four primes `7,23,47,103` force `w` even. Set `M=10^(w/2)`. The odd factors `M−1` and `M+1` are coprime, and each fails to be square. The former is three modulo four and the latter is two modulo three. Both require a prime of odd valuation, so their product cannot have prime squarefree part.

The candidates `39=3·13` and `87=3·29` also force even width, of at least six. Now `M−1≡7` and `M+1≡1` modulo eight. Both factors require a prime of odd valuation. Coprimality would assign one of the two primes of `s` to each factor. Their residues are three and five modulo eight in both cases. Neither can give the required seven modulo eight for `M−1` after multiplication by an odd square.

**Orders divisible by five.** The primes `31` and `71` force `w=5k` with `k≥3`. Set `M=10^k` and `A=M⁴+M³+M²+M+1`. The factors `M−1` and `A` of `10^w−1` are coprime, since their gcd divides five and five does not divide `M−1`. The first is three modulo four. The second lies strictly between the squares of `M²+M/2` and `M²+M/2+1`, as direct expansion shows. Thus the product cannot have prime squarefree part.

**The prime 79.** Its order forces `w=13k`. The number `10¹³−1` is `3·53` modulo `53²`. In the quotient `(10^(13k)−1)/(10¹³−1)`, the `k` summands are all one modulo 53. If 53 did not divide `k`, the prime 53 would therefore occur to odd valuation in `10^w−1`. This is incompatible with squarefree part 79. It suffices to consider `53|k`.

Write `M=10^k` and `A=1+M+⋯+M¹²`. Then `(M−1)A=10^w−1` and `gcd(M−1,A)=gcd(M−1,13)`. If `13|M−1`, expanding each power of `M=1+13h` modulo 169 gives `A≡13 (mod 169)`. Indeed the linear terms have coefficient `0+1+⋯+12=78`, a multiple of 13. It follows that `A/13` is coprime to `13(M−1)`. But `A/13≡5 (mod 8)`, since `8|M`. An odd divisor coprime to its complementary factor in `79z²` must be a square or 79 times a square, with residues one or seven. This is impossible.

If `13∤M−1`, the factors `A` and `M−1` are coprime. Since `M−1≡7 (mod 8)` is not square, the squarefree part 79 would belong to this factor and `A` would have to be a square. For this last step use the polynomial

```
P = M⁶ + M⁵/2 + 3M⁴/8 + 5M³/16 + 35M²/128 + 63M/256 + 231/1024.
```

Squaring gives coefficient one in degrees 6 through 12 and a coefficient strictly between zero and one in every degree 0 through 5. Hence

```
0 < A−P² < 1+M+⋯+M⁵ < M⁶/(M−1),
0 < √A−P < 1/(2(M−1)).
```

The second bound uses `√A+P>2M⁶`. The integer `1024P` is odd for even `M` because its constant term is 231. Thus `P` is at least `1/1024` below the next integer. Since `k≥53`, the upper bound on `√A−P` is strictly smaller than that distance. This also excludes square `A` and finishes the last case.

## Consequences for digit changes

The signed-jump identity in [the preceding proof](RESULT.md) gives `G=gcd(10^w−1,U,V)`, with `(10^w−1)/G` a square. Every prime in the squarefree part of `10^w−1` divides `G`. Thus `G≥111` at width at least three. If all rises lie in two adjacent cyclic positions, the sum `U` of their weighted sizes is a decimal shift of a value between 1 and 99 modulo `10^w−1`. Shifting past the seam is legitimate since ten is invertible modulo `10^w−1`. This forces `G≤99`, a contradiction. The argument with `V` gives the corresponding consequence for falls. Width two is already covered by the single-rise exclusion. The endpoint fractions are invariant under repetition, so the conclusion applies to the shortest period.

The number of pointed upper words excluded by this criterion, including repetitions of shorter excluded words, is 7,857,060 at width ten, 7,674,158,712,088,620 at width 101, and 6,042,587,484,799,036,650 at width 200. These counts include the single-rise and single-fall families.

To reconstruct the count at a primitive width `w≥2`, a single rise contributes `w(binom(w+9,9)−10)`. For two adjacent rises, pick successive digits `a<b<c`. The other `w−3` digits decrease weakly from `c` to `a`, so they form a multiset from `c−a+1` digits. With `h=c−a`, the resulting count is `w Σ (10−h)(h−1) binom(w+h−3,h)` over `2≤h≤9`. It is zero for `w=2`. Reversal counts falls. For overlaps of one rise and one fall subtract `45w(w−1)`. An overlap consisting of one rise and two neighboring falls uses three distinct digits, one occurrence of the middle digit, and positive lengths of the high and low plateaux. Subtract `120w(w−2)` for each orientation. For an overlap with two adjacent rises and two adjacent falls, the two middle digits may differ, yielding `w(w−3) Σ (10−h)(h−1)²` for `w≥4`, and zero otherwise. No proper power can have just one rise or just two neighboring rises, since the copies would repeat the rise at interval equal to their common length. Summing the resulting counts over primitive widths dividing the declared width includes all repetitions.

Run `python3 -I check_adjacent.py`. It checks all digit words through width five, the exact modular orders, the squarefree-candidate list, every rational coefficient inequality for `P²`, and the squarefree bound through width 1,200. The proof above covers every larger width as well.
