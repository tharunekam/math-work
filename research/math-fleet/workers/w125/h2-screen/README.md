# Necessary conditions for the registered two-block construction in A087597

The upper repeated block in `OMA.R_oeis_a087597_R1.H2` must be nonconstant. Its cyclic input and output endpoints must have joint rational-square denominator strictly greater than 1,500, in the normalization below. Every common block width from 1 through 100 is impossible for every starting input and every lower block. These statements constrain the registered construction. The infinitude of A087597 remains open.

The predecessor's 137 known triangular pairs and searches by increment ratio are independent of these conditions. The conditions apply to an arbitrary fixed decimal prefix, at any input or output index. [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5/reductions/oeis-a087597.R1.lean)

## Endpoint equations

Read all words here in the usual most-significant-digit-first order. The original definitions store the same words in reverse order. Let the common width be `L`, `q=10^L`, and `Q=q−1`. Write `H` for the fixed high prefix, `d` for its final digit, and `B` for the integer value of the `L`-digit upper block, padded with initial zeroes as necessary. The upper block ends in `d`. Let `E` be the `L` digits obtained by differencing the word formed by prepending `d` to that block. This is the cyclic adjacent difference of `B`, including its seam. Write `D(H)` for the adjacent-digit difference of the high prefix. Its value is zero on a single digit. There are `s` fixed base digits below `H`. Denote the positive input and output index increments in `H2` by `di` and `dj`.

The registered `H1` gives quadratic expressions for the input and output in `(q^k−1)/Q`. The three samples of `H2` identify these quadratics with the triangular polynomials at the prescribed indices, exactly as in the registered reduction. Dividing by `q^(2k)` and taking leading terms gives

```
di² = 2·10^s·Q·(QH+B)
dj² = 2·10^s·Q·(Q D(H)+E).
```

In fact, the limiting high word has value `H+B/Q`, and the limiting output high word has value `D(H)+E/Q`. The two triangular polynomials have leading terms `di²/(2Q²)` and `dj²/(2Q²)`. A lower digit block or finite middle word affects only lower-order coefficients.

It follows that `X=H+B/Q` and `Y=D(H)+E/Q` are rational squares times a common `c`. Take `c=2` for even `s` and `c=5` for odd `s`. For odd `s`, division by 20 and multiplication by 5 differ by a rational square. Write both as `X=c(a/v)²` and `Y=c(b/v)²` for a least common positive denominator `v`, with `a,b` integers. Each reduced square-root denominator is coprime to ten and its square divides `Q`. To see this, `X` and `Y` have denominators dividing `Q`, which is coprime to both 2 and 5. In a reduced root fraction any prime in the denominator contributes twice its valuation, and a factor from `c` can cancel at most one power. Thus no factor 2 or 5 survives in the root denominators. At every other prime there is no cancellation with `c`, giving `v² | Q`.

## The constant upper block

Suppose all letters of `B` are `d`. Then `B/Q=d/9` and `E=0`. The two integers `9H+d` and `D(H)` are in square class `c`. An integer of the form `c` times a rational square is `c` times an integer square when `c` is squarefree. Multiplication by nine does not change this class. Since `dj>0`, `D(H)>0`.

Write `H=10P+d` and let `t` be the last digit of `P`. If `9H+d=2a²`, then `5|a` and `9P+d` is a multiple of 5. Thus `t≡d (mod 5)`. The last digit of `D(H)` is `|t−d|`. Its evenness forces `t≡d (mod 2)`. If `9H+d=5a²`, then `2|a` and `9P+d` is even. In that case the multiple-of-five condition on `D(H)` supplies the congruence modulo 5. In both cases `t=d`. Deleting this last digit therefore divides both integers by ten and exchanges square classes 2 and 5. Repetition reaches a single-digit prefix, where the difference is zero. This contradicts `dj>0`.

`ConstantUpper.lean` proves the descent for every decimal function satisfying the two defining base and append equations. Its two named results depend only on `propext` and `Quot.sound` in Lean 4.33.1. The translation of the registered `H2` coefficient identities above is part of the mathematical argument of this packet; the kernel receipt here covers the stated descent and common-square-class cancellation lemmas.

## Screening all periodic residues independent of the prefix

Put `m=v²`. The fractional part of `B/Q` is `r/m`, with `r≡c a² (mod m)`. The cyclic input word is constant exactly when `9r≡0 (mod m)`, allowing the two integer endpoint representations with all zeroes or all nines. Likewise `E/Q=e/m` for some `0≤e≤m` with `e≡c b² (mod m)`. These tests involve neither `H` nor `D(H)`.

For `0<r<m`, the periodic digit immediately before the expansion of `r/m` is `−r/m (mod 10)`, taken as a digit from 0 to 9. Indeed `B=rQ/m` and `Q≡−1 (mod 10)`. Compute successive input digits by ordinary long division and take their differences starting at this preceding digit. The first `k` difference digits, interpreted as `z`, require `mz/10^k ≤ e ≤ m(z+1)/10^k`. Choose `10^k>m` so at most one integer remains. Check that its residue has the required square class, then compare the digit streams for one full joint period. Multiplication by ten is invertible modulo `m`, so the two remainder sequences return to their initial state. For `e=m`, use the all-nines expansion. This is the algorithm in `denominators.c`.

An independent test recovers the cycle from its least significant end. For `k` desired difference digits the last `k+1` cyclic input digits represent `−r/m mod 10^(k+1)`. Consecutive absolute differences of those digits give the number `z` represented by the last `k` difference digits. Any valid `e` satisfies `e≡−mz (mod 10^k)`. This gives an independent necessary test without computing a period or using a leading-digit interval. For `v≤400`, 184 potential pairs passed at 16 digits and all 184 failed at 32 digits. The backward computation agrees with the forward input counts for each denominator and each scale.

| Exact test | Coverage | Result |
| --- | ---: | --- |
| Forward long division | All 600 positive denominators `v≤1500` coprime to 10, both scales, 279,834,154 nonconstant input residues | Zero matching cyclic pairs |
| Backward congruences | All 160 positive denominators `v≤400` coprime to 10, both scales, 5,775,222 nonconstant residues | Zero surviving after 32 places |
| Concrete repeated-block words | All common widths `1≤L≤100`, 4,800 candidate words over the two scales, including constant words and repeated appearances at different widths | Zero nonconstant survivors |

For the last row, use the greatest `v` such that `v² | Q`. This one denominator covers all smaller divisors for the width. `replay_periods.py` validates 883 recursive prime certificates, multiplies the prime powers back to each `10^L−1`, and directly constructs every candidate block integer. The direct checker tests exact divisibility and square classes of the actual cyclic output integer against this greatest `v²`. The six values of `v` for these widths are 3, 9, 21, 27, 33 and 39. The certificates contain witnesses for Lucas's converse of Fermat's theorem, with a complete factorization of each `p−1` and a separately verified witness for each prime factor. Factorization hints can be discarded after verification. `lucas100.json` makes replay independent of any factoring service.

## Replay

```
lean -j1 -o ConstantUpper.olean ConstantUpper.lean
cc -Wall -Wextra -O2 -std=c17 denominators.c -o denominators
./denominators 1500 > denominator1500.log
python3 verify_backward.py 400 backward400.json
python3 replay_periods.py lucas100.json replayed.json
cmp direct100.json replayed.json
```

The Python commands use the standard library. `verification.json` records commands, exact counts, the compiler revision, source digests and axiom output. The forward replay gives the joint-denominator exclusion. The direct integer-word replay supplies a separate verification of all 100 individual widths.
