# The cyclic subgroup containing the rises must grow with the period

Let a nonconstant primitive H2 upper word have width `w=mn`. If every rise occurs at a position congruent to the same integer modulo `n`, the possible positions form a coset of size `m` in the cyclic group of positions. Let `T` be the sum of the positive jump sizes. Then

```
sf(10ⁿ−1) divides rad(mT),       1≤T≤9m.
```

Here `sf` denotes the squarefree part after removal of square factors, and `rad` is the product of all distinct prime divisors. The assertion applies independently to the falls, taking the absolute values of their jumps. In particular, for every fixed `δ∈(0,1/7)` there is an effective constant `cδ>0` such that `m≥cδ w^(1/7−δ)`. This bound concerns the number of positions available in the coset. Only some of those positions need have nonzero jumps.

## Transferring the squarefree part to a smaller exponent

Write `M=10ⁿ` and rotate the sign's weighted digit sum so that
`U=Σ aᵢ Mⁱ` with `0≤aᵢ≤9`, where `0≤i<m` and `Σaᵢ=T`. The endpoint constraint implies `sf(Mᵐ−1)|U`. Rotation preserves that divisibility since its effect modulo `Mᵐ−1` is multiplication by a power of ten.

Take any prime `p` of odd valuation in `M−1`. If `p∤m`, the geometric quotient `(Mᵐ−1)/(M−1)` is `m` modulo `p`, so `p` still has odd valuation in `Mᵐ−1`. Thus `p|U`. Reducing `U` modulo `p` gives `p|T` because `M≡1 (mod p)`. Each such prime divides either `m` or `T`, proving the divisibility assertion.

The resulting inequalities are `sf(10ⁿ−1)≤mT≤9m²`. The Mordell substitution in [SPAN.md](SPAN.md) gives `n≤C(ε) sf(10ⁿ−1)^(3(1+ε))` for every `ε>0`. Hence `w≤C′(ε)m^(7+6ε)`. Inverting this inequality gives the claimed power bound, uniformly over all choices of digits or occupied positions. In particular, a fixed set of rational positions in a period, with fixed common denominator and arbitrary digit changes, can occur at only finitely many primitive widths. A fully numerical upper bound for a given coset size is `w < 2m·10^40010·(9m²)^30000`. [H. M. Stark, Theorem 1 and the preceding explicit Baker bound](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2433.pdf)

There are also small unconditional exclusions. Remove 2 and 5 from `rad(m)`, obtaining `r`; neither prime divides `10ⁿ−1`. The divisibility assertion implies `sf(10ⁿ−1)≤rT≤9mr`. At `n≥3` the sharp lower bound is 111, so the following coset sizes are impossible.

| Coset size m | 1 | 2 | 3 | 4 | 5 | 8 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Upper bound 9mr | 9 | 18 | 81 | 36 | 45 | 72 | 90 |

For these seven sizes the cases `n=1,2` have width at most 20 and are already covered by the independent exact screening of all widths through 100. [Sharp lower bound](ADJACENT.md) · [Width screening](https://github.com/tharunekam/math-work/blob/50d14f9f5a54ab7f22671e5e81901386a48f21f1/research/math-fleet/workers/w125/h2-screen/README.md)

## Two rises at arbitrary positions

Suppose there are precisely two rises of sizes `a,b` and cyclic separation `j`. Define `g=gcd(w,j)` and `m=w/g`. Up to multiplication by a unit modulo `Q=10^w−1` the weighted sum is `a+b·10ʲ`. The same statements hold for exactly two falls.

* If `a=b` and `m` is odd, the word is excluded. In particular two equal rises at any separation are impossible at every odd width.
* If `a=b` and `g=1`, the word is excluded, including even widths.
* Two antipodal rises, `2j=w`, are impossible regardless of their sizes.

For the first two assertions use

```
gcd(10ʷ−1, 10ʲ+1) = 1             when m is odd,
                     10ᵍ+1        when m is even.
```

Indeed, put `N=10ᵍ` and `t=j/g`. Modulo the gcd, `Nᵐ=1` and `Nᵗ=−1`. When `m` is odd this forces the gcd to divide two, and the gcd is odd. When `m` is even, `t` is odd and coprime to `m`. An integer linear combination of `m,t` equal to one has odd coefficient on `t`, so `N=−1` modulo the gcd. Conversely `N+1` divides both powers with the indicated signs. Thus for equal rises the common divisor of `Q` and `a(10ʲ+1)` is at most nine when `m` is odd, and at most 99 when `m` is even and `g=1`. This falls below the necessary squarefree part at every `w≥3`. A two-digit cycle has only one rise.

For antipodal positions put `N=10^(w/2)`. An unequal pair would force `sf(Q)` to divide both `a+bN` and its product with `a−bN`, congruent to `a²−b²` modulo `Q`. But `0<|a²−b²|≤80`. For an equal pair the sum is `a(N+1)`. Every prime in `sf(N−1)` divides `sf(Q)` since `N−1` and `N+1` are coprime. These primes must then divide `a`. At `w≥4`, however, `sf(N−1)≥11>9`. This proves the antipodal assertion directly.

For arbitrary unequal amplitudes there is an additional finite integer test. Put `d=gcd(a,b)`, `A=a/d`, and `B=b/d`. Then
`gcd(Q,a+b·10ʲ)` divides `d |Aᵐ−(−B)ᵐ|`. To see this, reduce `A≡−B·10ʲ` modulo `gcd(Q,A+B·10ʲ)`, raise to the `m`th power, and use `jm` divisible by `w`. Multiplying the resulting divisor bound by `d` gives the claim.

Run `python3 -I check_grid.py` to verify the gcd formulas on 4,950 separations and 400,950 weighted pairs through width 100, the smaller-exponent factor identity, and direct divisibility on small weighted grids. The global growth theorem concerns the proposed construction and leaves the infinitude of A087597 open.
