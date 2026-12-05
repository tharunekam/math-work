# At most 108w cyclic four-change words at primitive width w

For each fixed width `w≥3` there are at most **18** possible two-rise masks up to cyclic rotation for words with square reduced denominators at both endpoints. This bounds both the jump sizes and their separation. The same applies to two falls. Among words with exactly two rises and two falls, there are at most **108w cyclic words** and at most **108w² pointed words** of primitive width `w` satisfying these endpoint requirements. The bounds are uniform in all digit choices.

Write `s=sf(10ʷ−1)`. For a proposed unordered pair `a<b`, orient the cyclic positions by starting with the jump of size `a`; let `j` be the position of the jump of size `b`. Equal jump sizes are already excluded. Set `g=gcd(a,b)`, `t=s/gcd(s,g)`, `A=a/g` and `B=b/g`. The previous congruence requires `10ʲ≡−A/B mod t` with unit denominator. Only three can have been removed from `s` for two distinct decimal sizes, so the full-order theorem implies `ordₜ(10)=w`. There is therefore **at most one directed separation modulo `w` for each pair of magnitudes**. By the Jacobi table, at most 18 pairs survive at any width. This proves the first count. Given a factored repunit, the permitted separations can be recovered by tabulating the `w` powers of ten modulo each of `s` and, if relevant, `s/3`. [Jacobi obstruction](RESULT.md) · [Full-order theorem](../cyclic-turns/FULL_ORDER.md) · [Equal jumps](../cyclic-turns/EQUAL_PROGRESSION.md)

For four changes, fix the smaller rise at position zero. Choose the rise and fall pairs from the corresponding Jacobi set `P`. Their sums must agree because the digit values return to their starting point. The two ordered separations are now fixed, leaving at most `w` choices for the position of the smaller fall. A given signed sequence determines the digits up to an additive constant. Its range has width at least its largest jump, hence there are at most `10−max(a,b,c,d)` possible constants when the two pairs are `(a,b),(c,d)`. Invalid overlaps or an excessive digit range can only reduce the count. This gives the cyclic bound `C(P)w`, where

```
C(P) = Σ (10−max(a,b,c,d))
```

over ordered choices `(a,b),(c,d)∈P` with `a+b=c+d`. A pointed word is one of at most `w` rotations of a cyclic word. The exact finite sums for all Jacobi states give the following constants.

| Number of surviving pairs | 0 | 1 | 6 | 8 | 12 | 14 | 18 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Upper bound coefficient C(P) | 0 | 1 | 17 | 21 | 67 | 79 | 108 |

In the one-pair column the registered H2 construction admits zero four-change words by the stronger four-digit-alphabet exclusion. The counting argument above applies to the square-denominator conditions alone. Run `python3 -I replay_four.py` to compute each coefficient from the archived Jacobi states.
