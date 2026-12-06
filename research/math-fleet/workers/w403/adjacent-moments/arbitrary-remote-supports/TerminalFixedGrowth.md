# Growth of the fixed support at a prescribed difference of terminal orders

Let `k,j` be the ordinary and exceptional moving counts in a positive affine identity, with finite fixed bases of positive dyadic weights. Put `K=min(k+1,j+3)=2^A`, `Q=max(k+1,j+3)=K+g`. The established endpoint and empty-base theorem gives distinct orders and excludes an empty base. Let `E` denote the fixed base belonging to the **larger** terminal order `Q` and `D` the other. The previously established bounds imply `K≥16`. These hypotheses hold without a bound on velocities, moving multiplicities or fixed support heights.

**Theorem.** For `g≥4`, put `F=oddpart((g−1)!)`, `s=ν₂(g)`, `ℓ=⌊log₂(g−1)⌋` and `C_g=5+⌈log₂ F⌉+⌈log₂(g+1)⌉`. Then
\[
 A \le \ell+s+C_g\,2^{|E|+1}.
\]
For each prescribed gap, bounded fixed cardinality on the larger-order side thus bounds both moving counts, even if the other fixed base and all velocities vary. The proof specifies the required low marks of `E` and usually gives a tighter cutoff than the displayed estimate.

For `g=1` there is no positive ray. For `g=2,3`, the common least fixed exponent is exactly `A−1`. In these two cases every exact five-velocity ray therefore has `A≤31`, by the six-velocity theorem in `FiveVelocityFixedPrefix.md`.

## Reading the top coefficient

For an odd positive integer `c` the notation `ν₂(c−1)` is used below only when `c>1`. Write `oddpart(x)=x/2^{ν₂(x)}`. At top degree the full moving subset is unique, giving the exact odd identity
\[
 W_K(D)=fW_Q(E),\qquad
 f=\prod_{i=0}^{g-1}\operatorname{oddpart}(K+i).
\]
Indeed each moving weight is a power of two, the fixed moments are all odd, and division by two on the exceptional factorial disappears on taking odd parts. The original constant equality implies that the nonempty fixed bases have the same least exponent `h≥1`. For any `d≥1` and any such base, `ν₂(W_d−1)=ν₂(d)+h`: the smallest singleton has precisely this valuation and every other term is more divisible. More generally, adding a previously unused mark at exponent `e` changes `W_d(U)` by exactly `d 2^e W_{d+1}(U)`, of valuation `ν₂(d)+e`.

If `ν₂(Q)≠A`, subtraction of the constant terms in the top identity shows `ν₂(f−1)=h+min(ν₂(Q),A)` when `f>1`; if `f=1` the identity is impossible. For gap one the odd ratio is exactly one and `Q` is odd. For gap two, `f=K+1` and `ν₂(Q)=1`. For gap three, `f=(K+1)(K/2+1)`, so `f−1=(K/2)(K+3)` and `Q` is odd. These give the first three gap conclusions. More generally, whenever the two order valuations differ, an exact five-velocity identity with `f>1` must satisfy `1≤ν₂(f−1)−min(A,ν₂(Q))≤30`. The lower bound expresses positivity of the common fixed minimum and the upper bound uses the six-velocity theorem.

## The first two fixed blocks at gaps two and three

Put `h=A−1`, `X=2^h`, and for each fixed base write `M=∑2^(e−h)`. The previously proved minimum makes these normalized masks odd. In the formula below `M` denotes the mask of the larger-terminal base `E`, and `M_D` that of the other fixed base. The ordinary and exceptional masks are `M_C,M_B`.

The constant equality gives `M_C≡3M_B mod 2X`. Indeed the quadratic coefficient on the ordinary side is 2 and the exceptional one is 12. At the top, `W_K(D)≡1 mod 2X²`. For gap two, reducing the identity with `f=1+2X` modulo `2X²` gives `M≡−1 mod X`. For gap three, use `f=1+3X+2X²` modulo `X²` to obtain the same conclusion. Thus **every exponent from `h` through `2h−1` occurs in `E`**. The other base has mask `−3 mod X` when `E` is exceptional and `−1/3 mod X` when `E` is ordinary. In the latter case exactly the even offsets occur in the first block.

More precisely `M≡−1+cX mod X²`, with the following constants (all denominators are odd).

| Gap | Larger terminal is exceptional | Larger terminal is ordinary |
| --- | ---: | ---: |
| 2 | −2 | 2/3 |
| 3 | −5/3 | 1/9 |

To read the next block, the quadratic elementary symmetric sum of the normalized weights in `E` is `2/3 mod X`. The low weights are exactly `1,2,…,X/2` in powers of two, whose quadratic symmetric sum is `(X−1)(X−2)/3`; every other weight is divisible by `X`. For gap two expand the top identity modulo `2X³`. After cancelling `2X`, it gives
\[
 M+1\equiv X(M_D-3M-3e_2(E))\equiv X(M_D+1)\pmod{X^2}.
\]
Here and in the next line `e₂(E)` uses normalized weights. For gap three expand modulo `X³`. After cancelling `X`,
\[
 3(M+1)\equiv X(2M_D-2-11M-12e_2(E))
             \equiv X(2M_D+1)\pmod{X^2}.
\]
Now substitute `M_D≡−3` or `−1/3 mod X` from the constant equality. For example, at gap two with the larger terminal on the exceptional side, its first `2h` normalized bits are all one except offset `h+1`. Thus this exceptional base alone already has at least `2h−1` marks.

Combining the two small-gap cases with the general estimate, for every fixed `g` a sequence with `K→∞` must have unbounded cardinality of the larger-terminal fixed base. More generally `A=O(2^{|E|}g log(g+1))` for `g≥2`. Accordingly, if `|E|` is uniformly bounded then moving orders that tend to infinity must have unbounded difference, at least a constant times `log K/log log K` eventually. This last constant may depend on the chosen bound for `|E|`.

## The limiting mask at larger gaps

Assume `A>ℓ`, the only nontrivial case for the displayed bound. For each `1≤i<g` one has `ν₂(i)≤ℓ<A`. Consequently `oddpart(K+i)≡oddpart(i) mod 2^(A−ℓ)`. The `i=0` factor is one, giving `f≡F` at this precision. Also `W_K(D)≡1 mod 2^(A+1)` and `W_Q(E)≡W_g(E) mod 2^A`, since each rising factorial is a polynomial with integer coefficients in its order. Hence
\[
                  F W_g(E)\equiv1\pmod{2^{A-\ell}}.
\]

Since `F≥3`, if `F≢1 mod 2^(s+1)` the preceding congruence forces `A≤ℓ+s`. Otherwise start with the empty prefix `U` and append successively the exponent
\[
                  e=\nu_2(F W_g(U)-1)-s .
\]
The first `e` is positive. The correction from appending this mark has exactly the valuation of the existing nonzero discrepancy, so its addition removes that low bit and all successive exponents strictly increase. The discrepancy stays positive as an ordinary integer because `F≥3` and `W_g(U)≥1`; the process continues indefinitely. Equivalently, its union is the unique positive binary mask with 2-adic moment `W_g=1/F`. Two masks first differing at `e` have moment difference of exact valuation `s+e`, by the singleton update and the higher valuations of all later marks. Every actual `E` must therefore contain the same bits at positions `e<A−ℓ−s`.

Let `S_i` be the sum of the first `i` required exponents, and write the next exponent as `e_(i+1)`. For these `i` positive, distinct weights, comparison with the full subset gives
\[
 W_g(U)\le (g)_i\,2^{S_i}\prod_{e\in U}(1+2^{-e})
 < 4(g+i)^i2^{S_i}.
\]
Each term is obtained by deleting a subset from the top one. Removing a mark reduces the factorial multiplier, and the product is at most `exp(∑2^(−e))<4`. Thus
\[
 S_{i+1} \le 2S_i+\lceil\log_2 F\rceil+2
              +i\lceil\log_2(g+1)\rceil+i^2.
\]
Here `g+i≤(g+1)(i+1)` and `log₂(i+1)≤i`. Summing the recursive inequality using `∑2^(−i)=2`, `∑i2^(−i)=2` and `∑i²2^(−i)=6` gives `S_i≤C_g 2^i`. If `t=|E|` then the `(t+1)`st forced exponent cannot be below `A−ℓ−s`, proving the stated uniform bound. Keeping the exact next exponent in place of `C_g2^(t+1)` is a directly computable stronger version.

## Replay and scope

`node verify-terminal-growth.cjs` checks 11,123 odd-factorial stabilization congruences, 33,369 terminal-moment comparisons and both small-gap formulas at 122 orders. It also recovers 116 pairs of fixed mask prefixes from the two original equations, comparing both full blocks against the formulas in the table. For 130 admissible gaps through 192 it constructs the first 24 limiting positions and verifies them independently by ordinary bitwise lifting. The theorem is a constraint on the potential positive families of the registered adjacent-support problem of @kamijyojapan. Isolated configurations and families in which the fixed base grows remain possible under this argument.
