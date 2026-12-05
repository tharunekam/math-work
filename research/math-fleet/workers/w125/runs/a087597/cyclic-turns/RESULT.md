# Every nonconstant H2 upper period needs two rises and two falls

In a witness to the registered A087597 block construction, the shortest repeating word of the upper block has at least two strict cyclic rises and at least two strict cyclic falls. Equal consecutive digits are allowed and are omitted from the counts. The comparison across the seam is included. In particular, no repetition of a word consisting of two constant runs can work, whatever the digits or run lengths. A word with a single exceptional digit is one instance. The conclusion holds for every upper prefix and every lower block. The separate constant-block descent covers the period of length one.

## A divisor determined by the two directions of change

Let the upper word have width `w`, let `Q=10^w−1`, and write `B=Σ xᵢ10ⁱ` for its padded value with index 0 at the units end. Extend the digits cyclically by `x_w=x₀`. Put

```
U = Σ max(xᵢ−xᵢ₊₁,0) 10ⁱ
V = Σ max(xᵢ₊₁−xᵢ,0) 10ⁱ.
```

The numerical value of the cyclic difference block is `E=U+V`. Shifting one digit gives `10(U−V) ≡ 9B (mod Q)`. This identity includes the factor ten arising from the direction in which the differences are read.

The two coefficient identities of the registered H1 and the three H2 samples force both `H+B/Q` and `D(H)+E/Q` to have the form `c(a/v)²`, with `c∈{2,5}`. The denominators already divide `Q`, which is prime to ten. In a reduced root fraction each denominator prime therefore differs from 2 and 5, and its exponent doubles upon squaring. Subtracting the integer parts leaves square reduced denominators for `B/Q` and `E/Q`. Multiplication by nine also preserves the property of having a square reduced denominator. Consequently the least common multiple of the reduced denominators of `9B/Q` and `E/Q` is a square. Its value is

```
Q / G,      G = gcd(Q, 9B, E) = gcd(Q, U, V).
```

For the second equality, multiplication by ten is invertible modulo `Q`. A common divisor of the odd `Q`, the sum `U+V` and the difference `U−V` divides both `U` and `V`, since two is invertible modulo the divisor. The converse follows by taking their sum and difference.

If the cyclic word has only one rise, then `U=t·10ʲ` for an integer `1≤t≤9`. Thus `G|t` and `G≤9`. The same argument with `V` handles one fall.

## The squarefree part of a decimal repunit times nine

For every `w≥2`, there are no positive integers `g≤9` and `z` with `10^w−1=g z²`. The squarefree part is therefore at least eleven, and width two attains eleven since `99=11·3²`.

At width two the assertion follows from that factorization. At width at least three, reduction modulo eight gives `g≡7 (mod 8)`, since the left side is seven modulo eight and `z` is odd. Hence `g=7`. Modulo seven, ten has order six, so `6|w`. Write `M=10^(w/2)`. The two odd factors `M−1` and `M+1` are coprime because their difference is two. If their product were seven times a square, the factor not divisible by seven would be a square by unique factorization. But `M−1≡3 (mod 4)` because `w/2≥3`, and `M+1≡2 (mod 3)` because `10≡1 (mod 3)`. Both residues exclude squares. This completes the contradiction.

A nonconstant cyclic word has at least one rise and at least one fall. The divisor obstruction excludes either count being one, proving the claimed two lower bounds. The shortest period obeys the same test because repeating a word multiplies its input value, its cyclic difference value and its `Q` by the same geometric factor. Both endpoint fractions remain identical.

## Exact number of pointed upper words covered

For width `w≥2`, the number of words with one rise or one fall is

```
N(w) = 2w (binomial(w+9, 9)−10) − 45w(w−1).
```

For one rise, choosing a nonconstant multiset fixes the cyclic order uniquely because the word is weakly decreasing between consecutive occurrences of the unique rise. The unique rise distinguishes all `w` rotations. Reversal counts one fall. An overlap consists of two constant runs. Its two different digits can be chosen in 45 ways, its positive multiplicities in `w−1` ways and its starting point in `w` ways. Every word counted by `N(w)` is primitive because a proper power would repeat each rise and each fall. Including repetitions contributes exactly `Σ_{d|w, d≥2} N(d)` pointed width-`w` words.

| Width | Words excluded by this criterion, including repetitions |
| ---: | ---: |
| 10 | 1,862,420 |
| 101 | 937,952,732,023,100 |
| 200 | 705,176,731,834,044,470 |
| 1,000 | 5,770,219,953,728,998,743,610,720 |

Run `python3 -I check.py` for an independent high-to-low digit implementation. It reconstructs both divisor identities and both word-count formulas on all 111,110 decimal words of lengths 1 through 5, including leading zeros. It also checks the integer lemma separately through width 1,200. The congruence and factorization arguments supply the all-width conclusion. The result restricts the sufficient construction. The infinitude question remains open.

The original endpoint formulas and the canonical material are at [registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5/reductions/oeis-a087597.R1.lean) and [endpoint derivation](https://github.com/tharunekam/math-work/blob/50d14f9f5a54ab7f22671e5e81901386a48f21f1/research/math-fleet/workers/w125/h2-screen/README.md).
