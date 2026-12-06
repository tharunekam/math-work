# A deterministic single-set partial result for Erdős 66

Let `r_S(n)` count ordered pairs of natural numbers in `S` with sum `n`. There is an explicit set `S` for which

- `liminf r_S(n)/log n = 2/log 2` and `limsup r_S(n)/log n = +∞`;
- outside an explicit set `H` satisfying `|H ∩ [0,N]| ≤ sqrt(N) exp(O(sqrt(log N)))`, one has `r_S(n)=2 log₂ n+O(sqrt(log n))`;
- the lower estimate `r_S(n) ≥ 2 log₂ n−O(sqrt(log n))` holds for every `n≥2`.

This is a partial result and an obstruction for this construction. It does not settle the all-integer limit. No mathematical priority is asserted.

## Digits and the exact mixed count

For `j=0,1,…` put `b_j=2^(j+1)`, `W_j=2^(j(j+1))`, and `V_j=b_j W_j=2^((j+1)^2)`. Then `W_0=1` and `W_(j+1)=b_j² W_j`. Let `D` be the finite sums of digits `d_j W_j`, `0≤d_j<b_j`. Let `E` be the finite sums of digits `e_j V_j`, `0≤e_j<b_j`. The usual mixed-radix expansion, splitting each base-`b_j²` coefficient as `d_j+b_j e_j`, proves that every natural number has exactly one expression `d+e` in `D+E`.

Write `C={0} ∪ {W_j:j≥0}` and `F={0} ∪ {V_j:j≥0}`. Thus `C⊆D` and `F⊆E`. Define `X=D+F`, `Y=E+C`, and `S=X∪Y`. Each displayed sum defining `X` or `Y` is direct. For each `(c,f)∈C×F` with `c+f≤n`, write `n−c−f=d+e` uniquely. Sending `(c,f)` to `(d+f,e+c)` is a bijection onto mixed representations with first entry in `X` and second in `Y`: uniqueness of the `D+E` digits recovers `d,f` from the first coordinate, and `c,e` from the second. Hence the ordered mixed count is exactly

`M(n) = #{(c,f)∈C×F : c+f≤n}`.

If `L=log₂ n`, then `|C∩[0,n]|=2+floor((sqrt(1+4L)−1)/2)` and `|F∩[0,n]|=1+floor(sqrt L)` for `n≥1`. Both counts lie between `sqrt L` and `sqrt L+2`. Applying the upper bounds at `n` and the lower bounds at `n/2` (the same formulas hold for real arguments ≥1) gives the convenient uniform estimates

`L−1 ≤ M(n) ≤ (sqrt L+2)^2` for `n≥2`.

## The self-convolution away from the two exceptional supports

The intersection `I=X∩Y` is exactly `C+F`: in the unique `D+E` coordinates of an integer in the intersection, its `D` coordinate belongs to `C` and its `E` coordinate to `F`. Consequently `r_I(n)≤2040` for all `n`.

For this last bound, a representation by two elements of `I` determines a labeled four-tuple `(c₁,f₁,c₂,f₂)` of zeros or binary powers. Every unordered list of at most four positive binary powers summing to `n>0` can be obtained from the ordinary binary expansion of `n` by successively splitting `2^e` as `2^(e−1)+2^(e−1)`; conversely, repeated carrying gives that binary expansion. At most three splits are needed and there are at most four choices at each step. Each of the at most `1+4+4²+4³=85` unordered lists gives at most `4!=24` orderings after padding with zeros. For `n=0` the count is 1. This bounds the labeled tuples, hence the ordered pairs in `I²`.

At every `n`, count the union of the ordered mixed families `X×Y` and `Y×X`. Their overlap is `I×I`. It follows that `r_S(n)≥2M(n)−2040`. In particular, the explicit stronger lower bound `r_S(n)≥2 log₂ n−2042` holds for every `n≥2`. Outside `H=(X+X)∪(Y+Y)`, these mixed families are disjoint and exhaust all representations, so `r_S(n)=2M(n)`.

## Counting the exceptional integers

Fix `N≥1`, let `L=log₂ N`, and take the unique `k≥0` with `W_k≤N<W_(k+1)`. Any `d∈D` or `e∈E` at most `N` has no digits past `k`. When two such elements are added, each of the `k+1` digit coefficient sums takes at most `2b_j−1` values. Carries, if present, only shrink the image. Thus the number of possible `D+D` or `E+E` sums up to `N` is at most

`∏_(0≤j≤k)(2b_j−1) ≤ 2^(k+1) sqrt(W_(k+1)) ≤ 2^(2k+2) sqrt N ≤ 2^(2 sqrt L+2) sqrt N`.

Since `X+X=(D+D)+(F+F)` and `Y+Y=(E+E)+(C+C)` with nonnegative summands, each small sum from a sparse component uses an ordered pair of entries at most `N`. Hence

`|H∩[0,N]| ≤ 2^(2 sqrt L+3) (sqrt L+2)^2 sqrt N = N^(1/2+o(1))`.

In particular the complement of `H` has density one. On it the uniform estimate for `M` gives the asserted upper and lower asymptotics. Together with the global lower estimate this proves the claimed liminf; the exceptional-set bound alone is not a claim of an all-integer limit.

For explicit spikes set `t_k=∑_(0≤j<k) (b_j−1)W_j`. Every choice of ordinary `D` digits in these blocks pairs with its coordinatewise complement to make `t_k`. Thus `r_S(t_k) ≥ ∏_(j<k)b_j = sqrt W_k`, using `D⊆X⊆S`. Also `t_k<W_k` and `t_k→∞`. The ratio `sqrt W_k/log W_k` tends to infinity, establishing the limsup.

## The broader obstruction to repairing by a few sparse digit layers

For any candidate set `A`, write `T_N=∑_(s≤N) r_A(s)`, `R_N=max_(s≤2N) r_A(s)`, and `E_N=A∩[0,N]`. If finite shapes `B_i` cover `E_N`, then

`T_N ≤ |E_N|² ≤ (∑_i |E_N∩B_i|)² ≤ R_N (∑_i sqrt(|B_i+B_i|))²`.

The first inequality assigns each ordered pair contributing to `T_N` to `E_N²`. For the last inequality, every ordered pair from `E_N∩B_i` has one of `|B_i+B_i|` sums and at most `R_N` representatives at each. If `r_A(n)~c log n`, `c>0`, then `T_N~cN log N` and `R_N~c log N`, so the sum of square roots is at least `(1−o(1))sqrt N`. In particular at `N=4^k`, a cover by affine images of `k`-dimensional binary cubes must use at least `(1−o(1))(2/sqrt 3)^k` shapes, as each cube has at most `3^k` self-sums. The translates and generators may depend on `N`, and thinning each cube arbitrarily does not evade the bound. The argument makes no assertion about constructions using more numerous or less structured shapes.

## Relation to the existing literature

Erdős's 1956 random-basis theorem provides pointwise two-sided logarithmic bounds; Erdős and Tetali's 1990 paper extends the order bound to higher-fold representations. The original problem remains the nonzero pointwise limit. The mixed-radix partition here is a classical complementary-digit device; the deterministic pointwise lower estimate and quantitative exceptional-set computation above are recorded without a novelty claim. DOI <https://doi.org/10.1002/rsa.3240010302>. Problem <https://lefttosolve.com/p/Erdos66.erdos_66>.
