# Effective growth of the span of the positive and negative digit changes

Let `w` be the length of the shortest cyclic upper period in registered H2 data for A087597. For each sign, let its span be the smallest number of consecutive cyclic positions containing every jump of that sign. Both signs occur because the period is nonconstant. Write `h` for either span. For every `δ∈(0,1/3)` there is an effectively computable constant `Cδ` such that

```
h ≥ (1/3−δ) log₁₀(w) − Cδ.
```

In particular, a fixed bound on the span of either sign permits only finitely many primitive widths. A direct fully numerical cutoff is `w < 2·10^(40010+30000h)`. The numerical cutoff is very large. For short spans the elementary exclusions in [ADJACENT.md](ADJACENT.md) are stronger.

## From a cyclic span to a squarefree part

Put `Q=10^w−1=s z²` with `s` squarefree. The signed-jump argument gives `s|gcd(Q,U,V)`, where `U,V` are the base-ten sums of the positive and negative jump sizes. Rotate the positions so the jumps of the chosen sign occupy positions 0 through `h−1`. This multiplies its weighted sum by a power of ten modulo `Q`. Since `s|Q`, the rotated sum is still divisible by `s`. It is an integer between one and `10^h−1`. Hence

```
s ≤ 10^h−1,     h ≥ ceil(log₁₀(s+1)).
```

This applies to each sign individually. The two spans may differ and the containing arcs may start in different places.

## Bounding the primitive width by Mordell's equation

Write `w=3n+r`, `0≤r≤2`, and `A=10^r`. The relation `s z²=A(10ⁿ)³−1` gives integer coordinates

```
X=s A 10ⁿ,       Y=s² A z,       Y²=X³−s³ A².
```

The Mordell constant is nonzero. Moreover `X≥10^(w/3)` because `n+r=(w+2r)/3`, and `A²≤10⁴`. For example, at `w=3` this substitution gives `X=1110`, `Y=36963` and `Y²=X³−111³`.

Stark's Theorem 1 bounds the logarithm of the maximum absolute coordinate of an integral point on `Y²=X³+K` by `c(ε)|K|^(1+ε)` for every `ε>0`, with `c(ε)` effectively computable. Applying it to `K=−s³A²` yields

```
(w/3) ln(10) < c(ε) · 10^(4(1+ε)) · s^(3(1+ε)).
```

Since `s<10^h`, taking decimal logarithms gives `h ≥ log₁₀(w)/(3(1+ε)) − C(ε)` for an effective constant independent of the word. Choose `ε=3δ/(1−3δ)` to obtain the claimed coefficient. [H. M. Stark, *Effective estimates of solutions of some Diophantine equations*, Acta Arithmetica 24 (1973), Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2433.pdf)

The explicit bound of Baker, stated in the same paper immediately before Theorem 1, instead gives `ln X < 10¹⁰ |K|¹⁰⁰⁰⁰`. Substituting `|K|≤10⁴s³<10^(4+3h)` and using `3/ln(10)<2` gives the displayed numerical cutoff. All widths above it are excluded for a fixed span regardless of the upper prefix, the lower block and the powers used to repeat the primitive period. The argument constrains the registered block construction and does not settle whether A087597 is infinite.
