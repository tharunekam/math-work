# Independent rational bounds for balanced supports

Let `T(k)=k(k−1)/2`. The four-role constructions in the [balanced-support proof](https://github.com/tharunekam/math-work/blob/796ca55cc19016987a9b75f19d710736cda70b9f/research/math-fleet/workers/w842/support/balanced-low-targets/README.md) use complete four-vertex positions. Identifying two opposite pairs of edges reduces the palette by two per complete position. Identifying all three opposite pairs reduces it by three. The three estimates below give a second proof that the expected number of dense sets of positions is smaller than one. They use the elementary four-block union bound and rational arithmetic.

For `q` labels per role and `f` slots per label, split `S` as evenly as possible into four integers `s_i`. The expected dense count is bounded by

$$
D(q)=\frac{\binom{4q}{S}\prod_{i=1}^4\binom{fs_i}{r}}{\binom{fq}{r}^3}.
$$

At fixed total size the product of the four binomial coefficients is largest for a balanced split by log-concavity. The bound counts all ways to choose an enclosing set of `S` labels, then the compatible slots for the fixed `r` positions.

For the parameters below, `S≤k+2`, `3S/2≤3r` and `q≥k≥3`. From `q` to `q+1`, each factor of the numerator's falling product grows by at most `1+3/(2q)`, since `q−(S−1)/4≥2q/3`. Each factor in the denominator's falling products grows by at least `1+1/q`. Bernoulli's inequality gives `1+3/(2q)≤(1+1/q)^(3/2)`. Consequently `D(q)≤D(k)`.

At `q=k`, bound the numerator coefficients using `binom(N,j)≤(1+z)^N/z^j`, with `z=1/3` for the enclosing set. For the denominator, a modal probability of a binomial distribution on `N+1` possible outcomes is at least `1/(N+1)`. If the denominator coefficient is one step beyond that mode and still below `N/2`, its raw binomial coefficient is at least the mode's coefficient. These estimates give `D(k)≤C(fk+1)^3R^k`.

| Family | Parameters | Block weight z | Denominator probability p | Upper bounds on C and R |
| --- | --- | --- | --- | --- |
| Three pairs, k divisible by 3 | f=5, S=k+2, r=2k/3+1 | 8/7 | 2/15 | 10800 and 5/6 |
| Two pairs, k even | f=7, S=k+2, r=k+1 | 4/3 | 1/7 | 500000 and 1/4 |
| Two pairs, arbitrary k | f=7, S=k+1, r=ceil(3k/4) | 3/4 | 3/28 | 300000 and 9/10 |

The exact constants for the first row are
`C=9(15/7)^10(7/8)^4` and `R=3(4/3)^4(15/7)^5(7/8)^(8/3)(13/15)^15(2/13)^2`.
For the second they are `C=9(7/3)^14(3/4)^4` and `R=3(4/3)^4(7/3)^7(3/4)^4(6/7)^21/6^3`.
For the third, the denominator probability has mode `floor(3k/4)`, since its binomial parameter is `3/28` and the trial count is `7k`. Use `floor(3k/4)≥3k/4−3/4` and `4ceil(3k/4)≤3k+3`. This gives `C≤3(7/4)^7(4/3)^3(25/3)^3` and `R^4=[3(4/3)^7(7/4)^7(25/28)^21]^4(3/25)^9`.

The [integer verifier](bounds.py) compares rational powers, checks the endpoint and decreasing ratio of each upper bound, and replays the remaining finite cases directly from binomial coefficients. The three upper bounds are below one from `k=180,22,400` respectively. The first table row also passes at every multiple of three from 9 through 177. The third passes at every integer from 73 through 399.

## Consequences for exact coloring

Take `m≥T(k−1)+4` and `m<T(k)`. For two pairs choose `h∈{2,3}` such that `x=m−h` has parity opposite to `T(k)`. All orders up to `k−1` are too small and order `k` misses by parity. For even `k`, order `k+1` also misses, and `T(k+2)−2(r−1)=T(k)+1>x`. For arbitrary `k`, use the third row when `m≤T(k+1)−2 floor(3k/4)+1`. Then `T(k+1)−2(r−1)>x`.

For three pairs and `k` divisible by three, choose `h∈{1,2,3}` with `x=m−h≡1 mod 3`. When `h=1`, assign every tail attachment the tail color. The shift is exactly one on every infinite subset. For larger `h`, every possible smaller shift `j` has `m−j` strictly between consecutive triangular numbers. The orders `k,k+1` miss modulo three, and `T(k+2)−3(r−1)=T(k)+1>x`.

For `c>25m`, the least admissible anchor order `n` satisfies `q=floor(n/4)≥k`, since `25(T(k−1)+4)−4−T(4k−1)=(9k²−63k+240)/2>0`. The two-pair construction requires at most `floor((3n−8)/2)≤6q` positions. The previous order of the required parity is at least `n−3`, and the desired total exceeds its triangular value plus the shift by at least two. For the three-pair construction, it suffices to consider `c≡m mod 3` by the established different-residue result. Admissible orders have `n≡2 mod 3` and at most `n−3≤4q` positions are needed. At equal multiplicity, two fixed positions agree in a role with probability `p=(f−1)/(fq−1)`. The two-pair conflict probability is `(2p−p²)²`. The three-pair probability is `6p²−8p³+3p⁴`, since any two equal roles repeat a recolored edge. Multiplying by the number of position pairs bounds the expected conflicts by less than 73 for `f=7,q≥73` and less than 49 for `f=5,q≥49`. After dense-set and conflict deletions the required capacities remain. The near-ratio theorem handles `c≤25m`. Earlier triangular offsets cover the first four targets in each interval, and the small integer orders are covered by the finite low-target results.
