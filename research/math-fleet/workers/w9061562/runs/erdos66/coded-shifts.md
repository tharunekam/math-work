# Bounded additive error off a square-root-exponent exceptional set

There is a computable set `S⊂ℕ`, a universal constant `K`, and an explicit set `H` of integers with

`|H∩[0,N]| ≤ sqrt(N) exp(O(sqrt(log N)))`

such that `r_S(n) ≥ 2 log₂ n − K` for every `n≥2`, while `|r_S(n)−2 log₂ n|≤K` for every `n≥2` outside `H`. Here `r` counts ordered representations. In fact the construction below allows `K=260`. The liminf of `r_S(n)/log n` is `2/log 2`, its limsup is infinite, and the complement of `H` has natural density one. No claim of a full solution or priority is made.

## Complementary binary positions

Let `P` comprise the first `j+1` binary positions in the interval `[j(j+1),(j+1)(j+2))` for each `j≥0`. Its complement `Q` comprises the last `j+1` positions in that interval. Let `D` and `E` be natural numbers supported on `P` and `Q`, respectively. Every integer has a unique `D+E` decomposition, by masking its binary expansion. In every initial interval of positions `[0,k)` there are at least `floor(k/2)` positions of `P`: the first half of each block is filled first. Write the elements of `P` in increasing order as `p_0,p_1,…`.

## Shifts with disjoint translates and Sidon intersection

For every integer `k≥128` set `c_k=2^k+d_k` for some `d_k∈D`, `d_k<2^k`. If the standard binary expansion of `k` has length `m`, form the word consisting of `m−1` zeros followed by the `m` bits of that binary expansion (most significant first). This has length `2m−1` and its initial string of zeros determines `m`, so these words are prefix-free. Require the bits of `d_k` in the positions `p_0,…,p_(2m−2)` in that order to spell the word. There are enough `P` positions below `k` to place the word. The other `P` positions below `k` remain free.

If `k≠l`, the lowest differing bit of `c_k` and `c_l` belongs to `P`: the first different assigned code bit is below both leading markers, every earlier `P` bit is fixed by both codewords, and all earlier `Q` bits vanish. Thus the 2-adic valuation of `c_k−c_l` belongs to `P`. For distinct elements of `E` their lowest differing bit belongs to `Q`. This proves that `E+c_k` and `E+c_l` are disjoint, including after arbitrarily filling the free bits of the codewords.

Define `h(k)=k` when `k∈P`; otherwise `h(k)` is the first position of `P` after `k`. The intersection `D∩(E+c_k)` consists of the single integer `i_k=2^h(k)+d_k`. If `k∈P`, the supports of `c_k` and any `e∈E` are disjoint and only `e=0` works. If `k∈Q`, the number `d_k` has zero bits in the entire `Q` block containing `k` and all positions above `k`. To clear that `Q` block, the `E` summand must contribute exactly `2^h(k)−2^k`. Its bits in lower blocks must all vanish because they are disjoint from `d_k`. This unique carry lands in an unoccupied `P` bit, so all higher `E` bits must vanish as well.

Choose `d_k` in order of increasing `k` so that all unordered pair sums of the `i_k` (allowing a repeated element) are distinct. Start with no terms. With `t` old terms, a new `x` must be distinct from them; a collision of `x+a` with a previous sum forbids some value `b+c−a` of which there are at most `t³`; a collision of `2x` with a previous sum forbids at most `t²` values. Collisions between `x+a` and `x+b` for distinct old terms are impossible. A collision of `2x` with `x+a` is already excluded by distinctness. Fewer than `3(k+1)³` possible new values are forbidden. Each free bit choice gives a different candidate `i_k`. Their number is at least

`2^(floor(k/2)−2 floor(log₂ k)−1) ≥ 2^(k/2)/(4 k²) > 3(k+1)³   (k≥128)`.

For the last strict inequality verify it at `128`; the ratio of the left factor `2^(k/2)` to `k²(k+1)³` increases thereafter because the multiplicative growth of the denominator is at most `(129/128)^5<sqrt 2`. Taking the least admissible `d_k` is a deterministic computable choice. Write `C={c_k:k≥128}`, `Y=E+C`, `S=D∪Y`, and `I=D∩Y`. The preceding calculation gives `I={i_k:k≥128}`. Its Sidon property implies `r_I(n)≤2` for every `n`.

## Representation identities, exceptional set, and spikes

The translates defining `Y` are disjoint. For each `k` with `c_k≤n`, the equation `d+e=n−c_k` has exactly one solution in `D×E`. Thus `r_(D,Y)(n)=M(n):=#{k:c_k≤n}`. Since `2^k≤c_k<2^(k+1)`, for `n≥2^128` and `t=floor(log₂ n)`, one has `t−128≤M(n)≤t−127`. For smaller `n`, `M(n)=0`. For every `n≥2` this implies `|M(n)−log₂ n|≤129`.

The two ordered families `D×Y` and `Y×D` overlap only in `I×I`. Therefore `r_S(n)≥2M(n)−2` everywhere. If `n` lies outside `H=(D+D)∪(Y+Y)`, its representations are precisely the two disjoint mixed families, yielding `r_S(n)=2M(n)`.

For an explicit exceptional-count estimate, let `L=log₂ N` and `j` be determined by `2^[j(j+1)]≤N<2^[(j+1)(j+2)]`. The number of sums up to `N` in either `D+D` or `E+E` is at most

`∏_(a=0)^j(2^(a+2)−1) ≤ 2^(2 sqrt L+2) sqrt N`.

The bound follows by summing the base-`2^(a+1)` digits of both inputs coordinatewise. The cardinalities of their sum choices multiply; carries can only shrink the resulting image. The product is at most `2^(j+1) 2^((j+1)(j+2)/2)` and `2^((j+1)(j+2)/2)≤2^(j+1)sqrt N`. Finally `Y+Y=E+E+C+C`, all summands are nonnegative and `|C∩[0,N]|≤L+1`. Consequently

`|H∩[0,N]| ≤ (1+(L+1)²) 2^(2 sqrt L+2) sqrt N`.

The exact self-spikes survive because `D⊆S`. Let `t_j` have a 1 in every `P` position below `j(j+1)` and no other bits. All `2^(j(j+1)/2)` digit subsets of that mask pair with their complement to give `t_j`. In particular `r_S(t_j)≥2^(j(j+1)/2)` whereas `log₂(t_j)<j(j+1)` for `j≥1`.

## Why random finite exact interval tilings retain spikes

More generally, if nonempty finite `U,V⊂ℕ` have full sumset `U+V=[0,m−1]` and every sum has a unique representation, write `F_U(z)=∑_(u∈U) z^u` and similarly for `V`. Their product is `1+z+⋯+z^(m−1)`. Both factors are monic with constant term one. Every root has modulus one. The multiset of roots of each factor is closed under complex conjugation, which acts as inversion on these roots. Thus `F_U(z)=z^max(U) F_U(1/z)` and likewise for `V`; the constant-polynomial case is immediate. Consequently `r_U(max U)=|U|` and `r_V(max V)=|V|`, and `|U||V|=m`. Any set containing translates of these layers has a representation count at least `sqrt m` at the corresponding translated center. For an asymptotic obstruction one additionally needs the centers to occur at controlled scales, for example `O(m^C)` along unbounded `m`; arbitrary superexponential translations do not give that implication.
