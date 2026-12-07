# The actual relative-error exceptions and the barrier for exact tilings

This addendum concerns a computable partial construction for Erdős 66. It makes no priority claim.

## Definitions and assumptions for the finite estimate

Write `W_j=2^(j(j+1))`, `b_j=2^(j+1)`. Let `D` consist of finite sums `∑d_j W_j` with `0≤d_j<b_j`. For any set `B`, let `B(x)=|B∩[0,x]|` and let `r_B(n)` count ordered representations. The finite spike estimate applies to any set `S` containing `D`. In the coded-shift example, outside a set `H` with `H(N)≤sqrt(N) exp(O(sqrt(log N)))`, `|r_S(n)−2 log₂ n|≤260`.

For every real `N≥2` put `L=log₂ N`, `P=2^(2 sqrt L+4)` and `T=sqrt(N)/(2P³)`. Then

`#{0≤n≤N : r_S(n) ≥ T} ≥ T`.

Indeed, use the following three explicit inequalities:

1. `D(N/2) ≥ sqrt(N)/P`. Take `j` such that `W_j≤N/2<W_(j+1)`. The first `j` blocks give `∏_(a<j)b_a=sqrt(W_j)` integers below `W_j`. Also `sqrt(W_j)>sqrt(N/2)/2^(j+1)` and `j≤sqrt L`.
2. `D(N)≤P sqrt(N)`. For `W_k≤N<W_(k+1)`, all digits are in blocks `0,…,k`, which give at most `sqrt(W_(k+1))=2^(k+1)sqrt(W_k)≤2^(sqrt L+1)sqrt(N)` choices.
3. `|(D+D)∩[0,N]|≤P sqrt(N)`. The two digits in block `a` sum to one of `2b_a−1` coefficients. The product over `0,…,k` is at most `2^(k+1)sqrt(W_(k+1))≤2^(2 sqrt L+2)sqrt(N)`.

Since all ordered pairs from `D∩[0,N/2]` sum to at most `N`, the total mass `∑_(n≤N)r_D(n)` is at least `N/P²`. The part on which `r_D(n)<T` contributes at most `T P sqrt(N)=N/(2P²)`. Every remaining value is at most `D(N)≤P sqrt(N)`, since an ordered representation is determined by its first summand. The remaining `N/(2P²)` of mass therefore requires at least `T` distinct arguments. At each of these, `r_S(n)≥r_D(n)≥T`.

As `T=N^(1/2−o(1))`, for every fixed `η>0`, all sufficiently large `N` have `T>(2+η)log₂ N`. Thus at least `N^(1/2−o(1))` inputs up to `N` deviate from `2 log₂ n` by more than `η log₂ n`. Conversely, outside `H` a relative discrepancy of this size is possible only for finitely many small `n`, since the absolute error there is at most 260. The actual number of relative-error exceptions up to `N` is therefore `N^(1/2+o(1))`. This conclusion describes this construction; it is not a universal obstruction to smaller exceptional sets for unrelated `S`.

## Arbitrary exact interval and infinite tilings

Suppose nonempty finite `U,V⊂ℕ₀` satisfy `U+V=[0,m−1]` and every point of that interval has exactly one representation. Their indicator polynomials multiply to `1+z+⋯+z^(m−1)`. Each polynomial has constant and leading coefficient one, and all its roots lie on the unit circle. Each multiset of roots is closed under conjugation, hence inversion. The polynomials are consequently self-reciprocal, with the constant-polynomial case immediate. Thus each of `U,V` equals its reflection about half its maximum. In particular `r_U(max U)=|U|` and `r_V(max V)=|V|`. Since `|U||V|=m`, one count is at least `sqrt m`. Translations only move its argument by twice the shift.

Next suppose `U⊕V=ℕ₀`, and `A` contains fixed translates `u+U` and `v+V`. If one factor is `{0}`, the other is `ℕ₀`. Otherwise de Bruijn's classification identifies `U,V` as the two grouped subsystems of a mixed-radix digit sequence. Truncating its first `k` positions gives finite `U_k⊂U`, `V_k⊂V` which tile `[0,G_k−1]`, where `G_k` is the product of the first `k` radices and tends to infinity. The finite argument gives numbers `t_k≤G_k−1+2 max(u,v)` with `r_A(t_k)≥sqrt(G_k)`. Because `r_A(t)≤t+1`, the `t_k` tend to infinity. This excludes `r_A(n)=O(log n)` for any such `A`.

Reference for the classification: Melvyn B. Nathanson, *Additive systems and a theorem of de Bruijn*, American Mathematical Monthly 121, 5–17. <https://doi.org/10.4169/amer.math.monthly.121.01.005>.

## Finite replays

`verify_digital.py` checks the original two-sparse-shift construction, and `verify_coded.py` checks the canonical code/Sidon invariants for exponents 128–384, then all convolution coefficients on 0–65,535 for a nonempty smaller model. The latter's low-index toy code is distinguished from the canonical large shifts. The corresponding saved stdout files are `digital-replay.json` and `coded-replay.json`.
